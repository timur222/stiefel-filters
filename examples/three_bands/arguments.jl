# Both plot scripts accept the same cut option independently of their
# positional arguments (weights and, for the interactive plot, a window).
function threeband_arguments(args)
    positional = String[]
    options = (;)
    i = 1
    while i <= length(args)
        arg = args[i]
        if arg == "--upper-tiles" || startswith(arg, "--upper-tiles=")
            isempty(options) || throw(ArgumentError("--upper-tiles was given twice"))
            if arg == "--upper-tiles"
                i += 1
                i <= length(args) || throw(ArgumentError("--upper-tiles needs an integer"))
                value = args[i]
            else
                value = split(arg, '='; limit=2)[2]
            end
            options = (; upper_tiles=parse(Int, value))
        else
            push!(positional, arg)
        end
        i += 1
    end
    positional, options
end
