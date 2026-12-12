{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StableStems.Sixth where

-- The closed upper bound uses only the vanishing after five suspensions
-- from π₉(S³). A separate detector for ν² would give the marked group.
open import Cubical.Foundations.Prelude hiding (lift)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Sum.Base using (_⊎_; inl; inr)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.Homotopy.Group.Base using (π'; 1π'; π'Gr)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupEquiv)
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
open import StemSeven.FourthThrough using (module At; module Four)
open import StemSeven.FourthStem using (q; chart)
open import StemSeven.TwoLowerStems using (lift-six)
import StemSeven.LowerStableStems as Lower
import StemSeven.TwoRims as Tests
import StemSeven.NoOneSix as Six
import StemSeven.JamesCoordinates as Coordinates
open import StableStems.SixthSuspension public using (fifth-suspension-zero)
open import StableStems.SixthProducts using (G; square; module Values; dichotomy)
open import CayleyDicksonNuSquare public using (ν²; twice-ν²)
import TwoClassGroup

private
  open Coordinates.On q chart 8
  module U = GroupStr (snd A)
  module V = GroupStr (snd D)
  module W = GroupStr (snd G)
  H = Four.E 9
  inclusion = Q.A→B 9
  open IsGroupHom

  -- Subtract the suspended fibre coordinate. Exactness then gives a
  -- lift to S⁷, with the same fourfold suspension as the initial class.
  abstract
    lift : (y : fst A) →
      T.∥ Σ[ b ∈ π' 10 (S₊∙ 7) ] fst H (fst inclusion b) ≡ fst H y ∥₁
    lift y = T.map (λ { (b , r) → b , cong (fst H) r ∙ same })
      (Q.Ker-B→fib⊂Im-A→B 8 diff null)
      where
      x : fst D₃
      x = fst (representative y)
      z : fst A
      z = fst E x
      diff : fst A
      diff = y U.· U.inv z
      null : fst ∂ diff ≡ V.1g
      null = pres· (snd ∂) y _ ∙ cong (fst ∂ y V.·_)
        (presinv (snd ∂) z ∙ cong V.inv (snd (representative y))) ∙ V.·InvR _
      same : fst H diff ≡ fst H y
      same = pres· (snd H) y _ ∙ cong (fst H y W.·_)
        (presinv (snd H) z ∙ cong W.inv (fifth-suspension-zero x) ∙ GroupTheory.inv1g G) ∙ W.·IdR _

    composite : (b : π' 10 (S₊∙ 7)) → At.Via 3 9 6 (fst inclusion b)
    composite = ST.elim (λ _ → isProp→isSet T.squash₁) λ b → T.∣ q , b , refl ∣₁

abstract
  factorization : Lower.Sixth
  factorization y = T.rec T.squash₁ (λ { (x , p) → T.rec T.squash₁
    (λ { (b , r) → subst (At.Via 7 13 10) (r ∙ p)
      (Four.through 9 6 _ (composite b)) }) (lift x) })
    (lift-six Tests.four Tests.five Six.six y)

  two-classes : (x : π' 14 (S₊∙ 8)) → T.∥ (x ≡ 1π' 14) ⊎ (x ≡ ST.∣ ν² ∣₂) ∥₁
  two-classes x = T.map (λ { (a , b , p) → subst Values.Either p (dichotomy a b) })
    (factorization x)

  exponent-two : (x : fst G) → pos 2 ℤ[ G ]· x ≡ W.1g
  exponent-two = TwoClassGroup.Covered.exponent-two G square two-classes

Nonzero : Type₀
Nonzero = ¬ (ST.∣ ν² ∣₂ ≡ (1π' 14 {A = S₊∙ 8}))

private module Marked (nz : Nonzero) = TwoClassGroup.At G square nz two-classes

sixth-stem : Nonzero → GroupEquiv (ℤGroup/ 2) (π'Gr 13 (S₊∙ 8))
sixth-stem nz = Marked.equivalence nz

sixth-stem-at-one : (nz : Nonzero) → fst (fst (sixth-stem nz)) (1 , tt) ≡ ST.∣ ν² ∣₂
sixth-stem-at-one nz = Marked.at-one nz
