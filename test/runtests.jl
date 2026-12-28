module SiegelAudit
include("stiefel/siegel_audit.jl")
end

module SurfaceThetaLogTest
include("stiefel/surface_theta_log.jl")
end

include("four_bands/runtests.jl")
include("three_bands/oscillating_threebands.jl")
include("two_bands/half_strip.jl")
include("three_bands/bounded_half_strip.jl")
include("three_bands/forward_half_strip.jl")
include("volumes_genus.jl")
include("haar_volumes.jl")
include("volumes_entropy.jl")
include("volumes_wp.jl")
