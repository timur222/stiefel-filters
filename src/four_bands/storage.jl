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

"""Rebuild a saved Julia filter and recheck its geometry."""
function load_filter(path)
    d = TOML.parsefile(path)
    get(d,"format_version",0)==1 || throw(ArgumentError("unrecognized filter format"))
    family = get(d,"family","polygon")
    if family == "cross"
        d["n"] == d["n1"] + d["n2"] || throw(ArgumentError("inconsistent degree for crossed filter"))
        return _restore_crossed(d["e"],d["endpoints"],d["n1"],d["n2"],d["T"],d["h"],
                                Tuple(d["levels"]),d["order"])
    end
    family == "polygon" || throw(ArgumentError("unrecognized filter family"))
    restore_model(; e=d["e"], endpoints=d["endpoints"], n=d["n"], m1=d["m1"], m2=d["m2"],
                  sides=d["sides"], trims=d["trims"], T=d["T"], order=d["order"])
end
