{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module StemSeven.JamesEta where

-- Two unstable tests suffice for the fourth-stem vanishing used by
-- the quaternionic long exact sequence in dimension eleven.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.GroupoidLaws using (rUnit)
open import Cubical.Data.Sigma using (ΣPathP)
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.Data.Sum.Base using (_⊎_; inl; inr)
open import Cubical.HITs.Sn using (S₊∙)
import Cubical.HITs.PropositionalTruncation as PT
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Group.Base
open import Cubical.Homotopy.Group.LES using (module π'LES)
open import Cubical.Homotopy.Group.SuspensionMap using (suspMap; suspMapπ'Hom; isSurjectiveSuspMap)
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open import HopfLiftDesuspension using (suspend-composite-at)
open import SuspendedEtaChain using (η₅; six-five-choice)
import HopfKernel.Brunerie as B
import StemSeven.JamesFourth as F

η₆ = suspMap 5 η₅
η₇ = suspMap 6 η₆
module W₄ = B.Quaternionic
module W₅ = B.Critical 3

wη : π' 8 (S₊∙ 4)
wη = ST.∣ W₄.w ∘∙ η₇ ∣₂

private
  raise : (k : ℕ) (u : S₊∙ (suc (suc (suc k))) →∙ S₊∙ (suc (suc k)))
    → ((x : π' (suc (suc (suc k))) (S₊∙ (suc (suc k)))) →
        PT.∥ (x ≡ 1π' _) ⊎ (x ≡ ST.∣ u ∣₂) ∥₁)
    → (x : π' (suc (suc (suc (suc k)))) (S₊∙ (suc (suc (suc k)))))
    → PT.∥ (x ≡ 1π' _) ⊎ (x ≡ ST.∣ suspMap (suc (suc k)) u ∣₂) ∥₁
  raise k u choose x = PT.rec PT.squash₁ (λ { (y , p) →
    PT.map (λ { (inl q) → inl (sym p ∙ cong (fst E) q ∙ IsGroupHom.pres1 (snd E))
              ; (inr q) → inr (sym p ∙ cong (fst E) q) }) (choose y) })
    (isSurjectiveSuspMap k x)
    where
    E = suspMapπ'Hom {A = S₊∙ (suc (suc k))} (suc (suc k))

  into-eta : π' 8 (S₊∙ 5) → π' 9 (S₊∙ 5)
  into-eta = ST.map (_∘∙ suspMap 7 η₇)

  abstract
    killed : isInKer F.E₄ wη
    killed = cong ST.∣_∣₂ (suspend-composite-at 6 7 W₄.w η₇)
      ∙ cong into-eta W₄.square-suspends-to-zero
      ∙ cong ST.∣_∣₂ (ΣPathP (refl , sym (rUnit refl)))

  zero-if-equal : {G H : Group₀} (f : GroupHom G H) {x y : fst G}
    → fst f x ≡ fst f y
    → isInKer f (GroupStr._·_ (snd G) x (GroupStr.inv (snd G) y))
  zero-if-equal {G} {H} f {x} {y} p =
    IsGroupHom.pres· (snd f) x _ ∙ cong₂ S._·_ p (IsGroupHom.presinv (snd f) y) ∙ S.·InvR _
    where module S = GroupStr (snd H)

module On (q : S₊∙ 7 →∙ S₊∙ 4) where
  module L = π'LES q
  boundary = L.B→fib 6
  post = L.A→B 7

  -- Only the image of π₈(S⁴) in the fibre is constrained here.
  BoundaryTest : Type₀
  BoundaryTest = (x : π' 8 (S₊∙ 4)) → PT.∥ isInKer boundary x
    ⊎ (fst boundary x ≡ fst boundary wη) ∥₁

  -- This test is equivalent to E²(q ∘ η₇) = 0 by the critical kernel.
  CompositionTest : Type₀
  CompositionTest = W₅.IsMultiple (fst F.E₄ ST.∣ q ∘∙ η₇ ∣₂)

  private
    H = compGroupHom F.E₄ F.E₅
    module V = GroupStr (snd (π'Gr 7 (S₊∙ 4)))
    module T = GroupStr (snd (π'Gr 9 (S₊∙ 6)))

    abstract
      after-post : CompositionTest → (x : π' 8 (S₊∙ 7)) → isInKer H (fst post x)
      after-post test x = PT.rec (T.is-set _ _)
        (λ { (inl p) → cong (fst H) (cong (fst post) p ∙ IsGroupHom.pres1 (snd post))
                 ∙ IsGroupHom.pres1 (snd H)
           ; (inr p) → cong (fst H) (cong (fst post) p) ∙ W₅.multiple→kernel _ test })
        (raise 4 η₆ (raise 3 η₅ six-five-choice) x)

      after-kernel : CompositionTest → (x : π' 8 (S₊∙ 4))
        → isInKer boundary x → isInKer H x
      after-kernel test x p = PT.rec (T.is-set _ _)
        (λ { (y , r) → cong (fst H) (sym r) ∙ after-post test y })
        (L.Ker-B→fib⊂Im-A→B 6 x p)

      kill : BoundaryTest → CompositionTest → (x : π' 8 (S₊∙ 4)) → isInKer H x
      kill small test x = PT.rec (T.is-set _ _) check (small x)
        where
        check : isInKer boundary x ⊎ (fst boundary x ≡ fst boundary wη) → isInKer H x
        check (inl p) = after-kernel test x p
        check (inr p) =
          sym (T.·IdR (fst H x)) ∙ cong (fst H x T.·_)
            (sym (IsGroupHom.presinv (snd H) wη
              ∙ cong T.inv (cong (fst F.E₅) killed ∙ IsGroupHom.pres1 (snd F.E₅))
              ∙ GroupTheory.inv1g (π'Gr 9 (S₊∙ 6))))
          ∙ sym (IsGroupHom.pres· (snd H) x (V.inv wη))
          ∙ after-kernel test _ (zero-if-equal boundary {x = x} {y = wη} p)

  abstract
    vanishing : BoundaryTest → CompositionTest → isContr (π' 11 (S₊∙ 7))
    vanishing small test = 1π' 11 , λ x → PT.rec (ST.squash₂ _ _)
      (λ { (a , p) → sym (IsGroupHom.pres1 (snd F.E₆))
        ∙ cong (fst F.E₆) (sym (kill small test a)) ∙ p })
      (F.triple-onto x)
