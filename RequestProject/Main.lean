import Mathlib
import RequestProject.Logics.Examples
import RequestProject.Logics.ILLConservative
import RequestProject.Logics.INCConservative
import RequestProject.Relevance.Embeddings
import RequestProject.Semantics.Boolean
import RequestProject.Semantics.BicartesianClosed
import RequestProject.Semantics.StarAutonomous

open scoped BigOperators
open scoped Real
open scoped Nat
open scoped Classical
open scoped Pointwise

set_option maxHeartbeats 8000000
set_option maxRecDepth 4000
set_option synthInstance.maxHeartbeats 20000
set_option synthInstance.maxSize 128

set_option relaxedAutoImplicit false
set_option autoImplicit false

set_option pp.fullNames true
set_option pp.structureInstances true
set_option pp.coercions.types true
set_option pp.funBinderTypes true
set_option pp.letVarTypes true
set_option pp.piBinderTypes true

set_option grind.warning false
