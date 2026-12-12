{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StemSeven.SquareTests where

-- Detect the first three James rim maps on η and η². The critical
-- column asks for a primitive infinite cyclic quotient modulo suspension.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.GroupoidLaws using (rUnit)
open import Cubical.Data.Sigma using (ΣPathP; _×_)
open import Cubical.Data.Nat using (ℕ; _+_; _∸_)
open import Cubical.Data.Nat.Order using (_≤_)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.HITs.Sn using (S₊∙)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Connected using (isConnectedFun≤; isConnectedSuc→isSurjection)
open import Cubical.Homotopy.Group.Base
open import Cubical.Homotopy.Group.SuspensionMap
  using (suspMap; suspMapπ'Hom; isConnectedSuspMap; isSurjectiveSuspMap)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom; compSurjective)
open import StemThree.FiniteFamilyBound using (Bound)
open import StemThree.BoundTransfers using (group-surjection-bound)
open import StemThree.SmallSphereBounds using (five-four-bound; five-three-bound)
open import StemSeven.LowerRims using (module A; module B; module C; module D)
open import StemSeven.JamesEta using (η₇)
import StemSeven.JamesStage as J

η₈ = suspMap 7 η₇
η₉ = suspMap 8 η₈
η² = η₇ ∘∙ η₈
Four : Type₀
Four = ¬ isInKer B.column ST.∣ η² ∣₂
Five : Type₀
Five = ¬ isInKer C.column ST.∣ η₉ ∣₂

E₅ = suspMapπ'Hom {A = S₊∙ 5} 9
E₆ = suspMapπ'Hom {A = S₊∙ 6} 10
module U = GroupStr (snd (π'Gr 10 (S₊∙ 6)))
Spans : Type₀
Spans = (x : π' 11 (S₊∙ 6)) → T.∥ Σ[ u ∈ π' 11 (S₊∙ 11) ] Σ[ v ∈ π' 10 (S₊∙ 5) ]
  (fst D.column u U.· fst E₅ v) ≡ x ∥₁
Six = isInjective D.column × Spans

private
  module M = J.At 2
  proj : M.Q.fib →∙ M.X
  proj = fst , refl
  module N = J.At 4
  module W = N.InDegree 10
  raise : (k : ℕ) → Bound 2 (π' (3 + k) (S₊∙ (2 + k)))
      → Bound 2 (π' (4 + k) (S₊∙ (3 + k)))
  raise k = group-surjection-bound (suspMapπ'Hom {A = S₊∙ (2 + k)} (2 + k))
    (isSurjectiveSuspMap k)

  step : (k : ℕ) → 1 ≤ ((2 + k) + (3 + k) ∸ (4 + k))
      → Bound 2 (π' (5 + k) (S₊∙ (3 + k)))
      → Bound 2 (π' (6 + k) (S₊∙ (4 + k)))
  step k conn = group-surjection-bound
    (suspMapπ'Hom {A = S₊∙ (3 + k)} (4 + k))
    (ST.elim (λ _ → isProp→isSet T.squash₁) λ f →
      T.map (λ { (g , p) → ST.∣ g ∣₂ , cong ST.∣_∣₂ p })
        (isConnectedSuc→isSurjection {n = 0}
          (isConnectedFun≤ 1 _ _ conn (isConnectedSuspMap (4 + k) (2 + k))) f))

  abstract
    eight : Bound 2 (π' 8 (S₊∙ 7))
    eight = raise 4 (raise 3 (raise 2 five-four-bound))
    nine : Bound 2 (π' 9 (S₊∙ 7))
    nine = step 3 (3 , refl) (step 2 (2 , refl) (step 1 (1 , refl)
      (step 0 (0 , refl) five-three-bound)))
    ten : Bound 2 (π' 10 (S₊∙ 9))
    ten = raise 6 (raise 5 eight)

    first : Four → ¬ isInKer A.column ST.∣ η₇ ∣₂
    first nz p = nz (cong ST.∣_∣₂ (cong (proj ∘∙_) (sym (∘∙-assoc M.rim η₇ η₈))
          ∙ sym (∘∙-assoc proj (M.rim ∘∙ η₇) η₈))
        ∙ cong (ST.map (_∘∙ η₈)) p ∙ cong ST.∣_∣₂ (ΣPathP (refl , sym (rUnit refl))))

    killed : (u : π' 11 (S₊∙ 11)) → isInKer E₆ (fst D.column u)
    killed u = sym (W.realize-bottom _) ∙ cong (fst W.realize)
      (N.Q.Im-fib→A⊂Ker-A→B 10 _ T.∣ fst D.post u , refl ∣₁)
      ∙ IsGroupHom.pres1 (snd W.realize)

    up : isSurjective E₆
    up = ST.elim (λ _ → isProp→isSet T.squash₁) (λ f →
      T.map (λ { (g , p) → ST.∣ g ∣₂ , cong ST.∣_∣₂ p })
        (isConnectedSuc→isSurjection {n = 0} (isConnectedSuspMap 10 5) f))

abstract
  onto-A : Four → isSurjective A.E
  onto-A p = A.detect eight ST.∣ η₇ ∣₂ (first p)
  onto-B : Four → isSurjective B.E
  onto-B p = B.detect nine ST.∣ η² ∣₂ p
  onto-C : Five → isSurjective C.E
  onto-C p = C.detect ten ST.∣ η₉ ∣₂ p
  onto-D : Six → isSurjective D.E
  onto-D p = D.onto (fst p)

  twice : Spans → isSurjective (compGroupHom E₅ E₆)
  twice cover y = T.rec T.squash₁ (λ { (x , q) → T.map (λ { (u , v , eq) → v ,
      sym (IsGroupHom.pres· (snd E₆) (fst D.column u) (fst E₅ v)
        ∙ cong (λ z → GroupStr._·_ (snd (π'Gr 11 (S₊∙ 7))) z (fst E₆ (fst E₅ v))) (killed u)
        ∙ GroupStr.·IdL (snd (π'Gr 11 (S₊∙ 7))) (fst E₆ (fst E₅ v)))
      ∙ cong (fst E₆) eq ∙ q }) (cover x) })
    (up y)
