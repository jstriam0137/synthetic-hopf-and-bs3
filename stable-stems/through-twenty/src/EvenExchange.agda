{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module EvenExchange where

-- For equal even spheres the transposition of a Toda representative,
-- followed by interchange of the pointed variables, induces inversion.
-- The target need not be connected or homogeneous.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous using (isHomogeneousPath; →∙Homogeneous≡)
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Isomorphism using (Iso; isoFunInjective)
open import Cubical.Data.Nat using (ℕ; suc; _·_; isEvenT)
open import Cubical.HITs.Sn using (S₊; S₊∙)
open import Cubical.HITs.Susp using (north; south; merid; Susp∙)
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Loopspace using (Ω; ΩfunExtIso)
open import Cubical.Homotopy.Group.Base using (π'Gr)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
import TodaReversal
import SphereDual
import SpherePairDetection
import AdditiveAdjunction
import LoopInverseAction
open ST using (∣_∣₂)

module At (n : ℕ) (even : isEvenT (suc n · suc n)) (W : Pointed₀) where
  X = S₊∙ (suc n)
  M = X →∙ W ∙
  G = π'Gr (suc n) M
  module E = TodaReversal.Exchange X X W using (Domain; classes; loop; transpose; travel)
  module P = SphereDual.Pairing W using (swap)
  module H = GroupStr (snd G)

  private
    module A = AdditiveAdjunction.On.At M n using (adj; down)
    module L = LoopInverseAction.At M n using (action; reverse)
    module S = SpherePairDetection.Swap (suc n) even using (module Axes)
    b = pt X
    ev : typ X → typ M → typ W
    ev x u = fst u x
    ext = ΩfunExtIso X W

    module For (t : E.Domain) where
      v = P.swap (E.transpose t)
      a : typ X → typ X → typ (Ω W)
      a x y = cong (ev y) (E.loop t x)

      left : (x : typ X) → refl ≡ a x b
      left x = sym (snd (Iso.fun ext (E.loop t x)))

      right : (y : typ X) → refl ≡ a b y
      right y = cong (cong (ev y)) (sym (rCancel (E.travel t b)))

      module Symmetry = S.Axes a refl left right using (swap)

      abstract
        -- The two choices of orientation for the meridian loop.
        normalize : (x : typ X) → fst (A.down t) x ≡ E.loop t x
        normalize x = doubleCompPath≡compPath (sym p) _ p
          ∙ cong (λ r → sym p ∙ r ∙ p)
            (cong-∙ (fst t) (merid x) (sym (merid b)))
          ∙ cong (sym p ∙_) (sym (assoc u (sym w) p))
          ∙ assoc (sym p) u (sym w ∙ p)
          ∙ cong (E.travel t x ∙_) (sym (symDistr (sym p) w))
          where
          p : fst t north ≡ pt M
          p = snd t
          u w : fst t north ≡ fst t south
          u = cong (fst t) (merid x)
          w = cong (fst t) (merid b)

        evaluate : (x y : typ X) → cong (ev y) (fst (A.down v) x) ≡ sym (a y x)
        evaluate x y = cong-∙∙ (ev y) (sym (snd v))
            (cong (fst v) (merid x ∙ sym (merid b))) (snd v)
          ∙ sym (rUnit _)
          ∙ cong-∙ (λ r → ev y (fst v r)) (merid x) (sym (merid b))
          ∙ cong (sym (a y x) ∙_) (sym (left y))
          ∙ sym (rUnit _)

        pointwise : (x : typ X) → fst (A.down v) x ≡ sym (fst (A.down t) x)
        pointwise x = isoFunInjective ext _ _
          (→∙Homogeneous≡ (isHomogeneousPath _ _) (funExt λ y →
            evaluate x y ∙ cong sym (Symmetry.swap y x ∙ cong (cong (ev y)) (sym (normalize x)))))

        opposite : ∣ A.down v ∣₂ ≡ fst L.reverse ∣ A.down t ∣₂
        opposite = cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousPath _ _) (funExt pointwise))

  abstract
    reverse : (t : E.Domain) → ∣ P.swap (E.transpose t) ∣₂ ≡ H.inv ∣ t ∣₂
    reverse t = isoFunInjective (fst A.adj) _ _
      (For.opposite t ∙ L.action ∣ A.down t ∣₂ ∙ sym (IsGroupHom.presinv (snd A.adj) ∣ t ∣₂))

    reverse-class : (x : fst G) → ST.map (P.swap {X} {Susp∙ (typ X)}) (E.classes x) ≡ H.inv x
    reverse-class = ST.elim (λ _ → ST.isSetPathImplicit) reverse
