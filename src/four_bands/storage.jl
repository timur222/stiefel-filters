"""Write a reusable compact filter in human-readable TOML."""
function save_filter(path, model::FilterModel)
    p = elliptic_constants(model.T)
    data = Dict("format_version"=>1, "n"=>model.n, "m1"=>model.m1, "m2"=>model.m2,
                "endpoints"=>model.endpoints, "e"=>model.geom.e, "order"=>model.geom.order,
                "T"=>model.T, "sides"=>string.(collect(model.sides)), "trims"=>collect(model.trims),
                "p"=>model.geom.p, "slit"=>model.geom.slit, "mu"=>p.mu, "log_mu"=>p.log_mu)
    open(io->TOML.print(io, data; sorted=true), path, "w")
    path
end

"""Save both the full and working intervals of a crossed-rectangle filter."""
function save_filter(path, model::CrossedFourBands)
    p = elliptic_constants(model.T)
    data = Dict("format_version"=>1, "family"=>"cross", "n"=>model.n,
                "n1"=>model.n1, "n2"=>model.n2, "T"=>model.T, "h"=>model.h,
                "levels"=>collect(model.levels), "order"=>model.geom.order,
                "e"=>model.geom.e, "endpoints"=>model.endpoints,
                "mu"=>p.mu, "log_mu"=>p.log_mu)
    open(io->TOML.print(io, data; sorted=true), path, "w")
    path
end

"""Store the physical slits and a copy of the resulting band endpoints."""
function save_filter(path, model::SlitFilter)
    # Keep levels as TOML integers even though depths are floating point.
    rows(side) = [Any[m,depth] for (m,depth) in side]
    data = Dict("format_version"=>1, "family"=>"slits", "n"=>model.n,
                "T"=>model.T, "order"=>model.order, "left"=>rows(model.left),
                "right"=>rows(model.right), "endpoints"=>model.endpoints)
    open(io->TOML.print(io, data; sorted=true), path, "w")
    path
end

function _load_slit_filter(d)
    function cuts(key)
        rows = d[key]
        rows isa AbstractVector && all(r -> r isa AbstractVector && length(r)==2 &&
            r[1] isa Int && r[2] isa Real && !(r[2] isa Bool), rows) ||
            throw(ArgumentError("expected [integer level, depth] pairs in $key"))
        Tuple{Int,Float64}[(r[1],r[2]) for r in rows]
    end
    f = slit_filter(d["n"],d["T"];left=cuts("left"),right=cuts("right"),order=d["order"])
    e = d["endpoints"]
    e isa AbstractVector && length(e)==length(f.endpoints) &&
        all(x->x isa Real && !(x isa Bool) && isfinite(x),e) &&
        all(isapprox.(e,f.endpoints;rtol=1e-9,atol=64eps(Float64))) ||
        throw(ArgumentError("saved endpoints disagree with the reconstructed slit filter"))
    f
end

"""Rebuild a saved Julia filter and recheck its geometry."""
function load_filter(path)
    d = TOML.parsefile(path)
    get(d,"format_version",0)==1 || throw(ArgumentError("unrecognized filter format"))
    family = get(d,"family","polygon")
    family == "slits" && return _load_slit_filter(d)
    if family == "cross"
        d["n"] == d["n1"] + d["n2"] || throw(ArgumentError("inconsistent degree for crossed filter"))
        return _restore_crossed(d["e"],d["endpoints"],d["n1"],d["n2"],d["T"],d["h"],
                                Tuple(d["levels"]),d["order"])
    end
    family == "polygon" || throw(ArgumentError("unrecognized filter family"))
    restore_model(; e=d["e"], endpoints=d["endpoints"], n=d["n"], m1=d["m1"], m2=d["m2"],
                  sides=d["sides"], trims=d["trims"], T=d["T"], order=d["order"])
end
