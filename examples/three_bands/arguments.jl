# Both plot scripts accept these options alongside their positional arguments.
function threeband_arguments(args)
    positional = String[]
    options = (;)
    i = 1
    while i <= length(args)
        parts = split(args[i], '='; limit=2)
        name = first(parts)
        if name in ("--upper-tiles", "--normalization")
            if length(parts) == 1
                i += 1
                i <= length(args) || throw(ArgumentError("$name needs a value"))
                value = args[i]
            else
                value = last(parts)
            end
            if name == "--upper-tiles"
                haskey(options, :upper_tiles) && throw(ArgumentError("$name was given twice"))
                options = merge(options, (; upper_tiles=parse(Int, value)))
            else
                haskey(options, :normalization) && throw(ArgumentError("$name was given twice"))
                value in ("paper", "welding") || throw(ArgumentError("$name expects paper or welding"))
                options = merge(options, (; normalization=Symbol(value)))
            end
        else
            push!(positional, args[i])
        end
        i += 1
    end
    positional, options
end
