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
    _check_saved_endpoints(f,d)
end

function _glue_parameters(model,family)
    glues = [Any[i,string(side),a,d,n,b] for (i,side,a,d,n,b) in model.glues]
    cuts = [Any[i,string(side),m,d] for (i,side,m,d) in model.cuts]
    Dict{String,Any}("format_version"=>1, "family"=>family, "n"=>sum(model.sizes),
        "root_n"=>first(model.sizes), "T"=>model.T, "order"=>model.order,
        "glues"=>glues, "cuts"=>cuts)
end

"""Store the ordered attachments and free slits in local sheet coordinates."""
function save_filter(path, model::GluedFilter)
    data = _glue_parameters(model,"glue")
    data["endpoints"] = model.endpoints
    open(io->TOML.print(io,data;sorted=true),path,"w")
    path
end

"""Save the marked matrix, the differential and the geometry labelling the sheets."""
function save_glued_periods(path,c::GluedSurface)
    data = _glue_parameters(c,"glue-periods")
    data["omega"] = collect.(eachrow(c.omega))
    data["direction"] = c.direction
    open(io->TOML.print(io,data;sorted=true),path,"w")
    path
end

function _read_glued_surface(d)
    number(x) = x isa Real && !(x isa Bool) && isfinite(x)
    side(x) = x in ("left","right")
    glues,cuts = get(d,"glues",nothing),get(d,"cuts",nothing)
    all(k->get(d,k,nothing) isa Int, ("root_n","n","order")) &&
        number(get(d,"T",nothing)) || throw(ArgumentError("invalid glued filter parameters"))
    glues isa AbstractVector && all(r -> r isa AbstractVector && length(r)==6 &&
        r[1] isa Int && side(r[2]) && number(r[3]) && number(r[4]) &&
        r[5] isa Int && number(r[6]),glues) ||
        throw(ArgumentError("expected [parent, side, level, depth, child size, child level] in glues"))
    cuts isa AbstractVector && all(r -> r isa AbstractVector && length(r)==4 &&
        r[1] isa Int && side(r[2]) && r[3] isa Int && number(r[4]),cuts) ||
        throw(ArgumentError("expected [sheet, side, integer level, depth] in cuts"))
    c = glued_surface(d["root_n"],d["T"];order=d["order"],
        glues=[(i,Symbol(s),a,l,n,b) for (i,s,a,l,n,b) in glues],
        cuts=[(i,Symbol(s),m,l) for (i,s,m,l) in cuts])
    d["n"] == sum(c.sizes) || throw(ArgumentError("inconsistent degree for glued filter"))
    c
end

"""Rebuild the local Abel charts and verify the saved marking and period matrix."""
function load_glued_periods(path)
    d = TOML.parsefile(path)
    get(d,"format_version",0)==1 && get(d,"family","")=="glue-periods" ||
        throw(ArgumentError("expected marked periods of a glued surface"))
    c = _read_glued_surface(d)
    Ω,D = get(d,"omega",nothing),get(d,"direction",nothing)
    g = source_genus(c)
    D==c.direction && all(x->x isa Int,D) &&
        Ω isa AbstractVector && length(Ω)==g &&
        all(row->row isa AbstractVector && length(row)==g &&
            all(x->x isa Real && !(x isa Bool) && isfinite(x),row),Ω) &&
        isapprox(reduce(vcat,permutedims.(Ω)),c.omega;atol=1e-10,rtol=1e-11) ||
        throw(ArgumentError("periods or direction disagree with the glued geometry"))
    c
end

function _check_saved_endpoints(f,d)
    e = get(d,"endpoints",nothing)
    e isa AbstractVector && length(e)==length(f.endpoints) &&
        all(x->x isa Real && !(x isa Bool) && isfinite(x),e) &&
        all(>(0),diff(e)) &&
        all(isapprox.(e,f.endpoints;rtol=1e-9,atol=64eps(Float64))) ||
        throw(ArgumentError("saved endpoints disagree with the reconstructed filter"))
    f
end

"""Rebuild a saved Julia filter and recheck its geometry."""
function load_filter(path)
    d = TOML.parsefile(path)
    get(d,"format_version",0)==1 || throw(ArgumentError("unrecognized filter format"))
    family = get(d,"family","polygon")
    family == "slits" && return _load_slit_filter(d)
    family == "glue" && return _check_saved_endpoints(glued_filter(_read_glued_surface(d)),d)
    if family == "cross"
        d["n"] == d["n1"] + d["n2"] || throw(ArgumentError("inconsistent degree for crossed filter"))
        return _restore_crossed(d["e"],d["endpoints"],d["n1"],d["n2"],d["T"],d["h"],
                                Tuple(d["levels"]),d["order"])
    end
    family == "polygon" || throw(ArgumentError("unrecognized filter family"))
    restore_model(; e=d["e"], endpoints=d["endpoints"], n=d["n"], m1=d["m1"], m2=d["m2"],
                  sides=d["sides"], trims=d["trims"], T=d["T"], order=d["order"])
end
