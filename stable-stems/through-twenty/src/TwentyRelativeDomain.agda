{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module TwentyRelativeDomain where

-- Keep the h₀ h₃² coordinate m at the third Adams stage.
-- The auxiliary integral coordinate provides a lift of Sq² Sq¹ m.
-- Thus the fifth differential can still use the Sq¹-term in row 6.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Bool.Base using (Bool; if_then_else_)
open import Cubical.Data.Nat.Base using (ℕ; _≡ᵇ_)
open import Cubical.Data.List.Base using ([]; _∷_)
open import Cubical.Data.Nat.Base using (_+_)
open import Cubical.Data.Unit using (tt)
open import Cubical.Homotopy.Connected using (isConnected; isConnectedSubtr)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM∙; 0ₖ)
open import Cubical.Homotopy.EilenbergMacLane.GroupStructure using (_+ₖ_; rUnitₖ)
open import Cubical.ZCohomology.Properties using (isConnectedKn)
open import HopfInvariantOne.Geometry.DeloopConnectivity using (connected-sigma)
open import HopfInvariantOne.Geometry.SteenrodConnecting using (Sq⁺∙)
open import HopfInvariantOne.Geometry.FiniteEMTower using (module Stage; EMCoordinates; Observations)
open import SteenrodChains using (count; Profile; Rows; profile; shift; _#_; Chain)
open import StableProfiles using (P3; P4; R4)
import SphereReductionDomain

module I = SphereReductionDomain.At 62
K = EM∙ ℤ/2

P : Profile
P = profile 10 λ n → if n ≡ᵇ 5 then 20 else if n ≡ᵇ 9 then 21 else shift P3 n

Q : Profile
Q = profile 6 (shift P4)

private
  tail : Chain → Chain
  tail [] = []
  tail (x ∷ l) = l

R : Rows
R n = if n ≡ᵇ 5 then (5 # (1 ∷ [])) ∷ tail (R4 5) else R4 n

test : Chain
test = 5 # (1 ∷ []) ∷ 3 # (4 ∷ []) ∷ 2 # (6 ∷ 2 ∷ 1 ∷ []) ∷
  2 # (8 ∷ 1 ∷ []) ∷ 0 # (12 ∷ 6 ∷ []) ∷ 0 # (15 ∷ 3 ∷ []) ∷ []

coordinates : Profile → EMCoordinates
EMCoordinates.count (coordinates R) = count R
EMCoordinates.degree (coordinates R) i = 43 + shift R (fst i)

add : {X : Pointed₀} (d : ℕ) → (X →∙ K d) → (X →∙ K d) → X →∙ K d
add d f g = (λ x → fst f x +ₖ fst g x) , cong₂ _+ₖ_ (snd f) (snd g) ∙ rUnitₖ d (0ₖ d)

module On (λ₆ : Bool) (X : Pointed₀) (o : Observations X (coordinates P3)) where
  module A = I.Product X
  open A using (B; p; q; j) public
  m : X →∙ K 60
  m = o (5 , tt)
  first = Sq⁺∙ 60 1 ∘∙ m
  third = Sq⁺∙ 61 2 ∘∙ first
  sixth : X →∙ K 61
  sixth = if λ₆ then add 61 (o (6 , tt)) first else o (6 , tt)

  adjusted : Observations B (coordinates P)
  adjusted (0 , _) = o (0 , tt) ∘∙ p
  adjusted (1 , _) = o (1 , tt) ∘∙ p
  adjusted (2 , _) = o (2 , tt) ∘∙ p
  adjusted (3 , _) = o (3 , tt) ∘∙ p
  adjusted (4 , _) = o (4 , tt) ∘∙ p
  adjusted (5 , _) = add 63 (third ∘∙ p) (I.s ∘∙ q)
  adjusted (6 , _) = sixth ∘∙ p
  adjusted (7 , _) = o (7 , tt) ∘∙ p
  adjusted (8 , _) = o (8 , tt) ∘∙ p
  adjusted (9 , _) = (Sq⁺∙ 60 4 ∘∙ m) ∘∙ p

  module F = Stage {X = B} {L = coordinates P} adjusted
  open F using (projection; next) public

  abstract
    connected : isConnected 44 (typ X) → isConnected 44 (typ B)
    connected c = connected-sigma 44 c (λ _ → isConnectedSubtr 44 20 (isConnectedKn 62))
