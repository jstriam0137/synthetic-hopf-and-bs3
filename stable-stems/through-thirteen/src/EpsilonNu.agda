{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module EpsilonNu where

-- Compare both orders by the join square. The second order is the
-- eleven-fold suspension of the original composite. We only need
-- vanishing, so the orientation of the join charts is immaterial.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function using (_∘_; idfun)
open import Cubical.Foundations.Pointed using (_→∙_; _∘∙_)
open import Cubical.Data.Sum.Base using (_⊎_; inl; inr)
open import Cubical.HITs.Sn using (S₊; S₊∙)
open import Cubical.HITs.SetTruncation using (∣_∣₂)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.Join as J
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom; 1π')
open import StemSeven.JamesJoin using (chart; left; natural; natural-left; up)
open import JoinInterchange using (module Side; module Compare; suspended; normalize-many)
open import SuspensionComposition using (raise; iterate; module Along; module Post)
open import Epsilon using (ε)
open import LowProducts using (ν)
import NuEpsilon
open IsGroupHom

module Mixed (f : S₊∙ 10 →∙ S₊∙ 7) (g : S₊∙ 18 →∙ S₊∙ 10) where
  private
    F = J.join→ (fst f) (idfun (S₊ 18))
    G = J.join→ (idfun (S₊ 7)) (fst g)
    H = J.join→ (idfun (S₊ 10)) (fst g)
    K = J.join→ (fst f) (idfun (S₊ 10))
    square : (x : J.join (S₊ 10) (S₊ 18)) → G (F x) ≡ K (H x)
    square (J.inl x) = refl
    square (J.inr y) = refl
    square (J.push x y i) = refl

    u = chart 18 (S₊ 10)
    v = left 7 (S₊ 10)
    a = Along.ordinary 9 6 19 f
    b = Along.ordinary 17 9 8 g
    c = Along.ordinary 17 9 11 g
    d = Along.ordinary 9 6 11 f

    module First = Side 27 24 16 F G (fst a) (fst b)
      (suspended 27 24 (up 18 (fst f))) (suspended 24 16 (up 7 (fst g)))
      u (chart 18 (S₊ 7)) (left 7 (S₊ 18)) v (natural 18 (fst f)) (natural-left 7 (fst g))
    module Second = Side 27 19 16 H K (fst c) (fst d)
      (suspended 27 19 (up 10 (fst g))) (suspended 19 16 (up 10 (fst f)))
      (left 10 (S₊ 18)) (left 10 (S₊ 10)) (chart 10 (S₊ 10)) (chart 10 (S₊ 7))
      (natural-left 10 (fst g)) (natural 10 (fst f))
    module Check = Compare 27 15 (G ∘ F) (K ∘ H) u v (b ∘∙ a) (d ∘∙ c)
    module A = GroupStr (snd (π'Gr 28 (S₊∙ 18)))

  x = ∣ raise 17 9 8 g ∘∙ raise 9 6 19 f ∣₂
  y = ∣ raise 9 6 11 f ∘∙ raise 17 9 11 g ∣₂

  abstract
    interchange : T.∥ (x ≡ y) ⊎ (x ≡ A.inv y) ∥₁
    interchange = T.map (λ { (inl p) → inl (sym l ∙ p ∙ r) ; (inr p) → inr (sym l ∙ p ∙ cong A.inv r) })
      (Check.compare square (First.read u v) (Second.read u v))
      where
      l : ∣ b ∘∙ a ∣₂ ≡ x
      l = cong ∣_∣₂ (cong₂ _∘∙_ (normalize-many 17 9 8 g) (normalize-many 9 6 19 f))
      r : ∣ d ∘∙ c ∣₂ ≡ y
      r = cong ∣_∣₂ (cong₂ _∘∙_ (normalize-many 9 6 11 f) (normalize-many 17 9 11 g))

    reverse-zero : ∣ f ∘∙ g ∣₂ ≡ 1π' 18 → x ≡ 1π' 29
    reverse-zero z = T.rec (A.is-set _ _) (λ {
      (inl p) → p ∙ q ; (inr p) → p ∙ cong A.inv q ∙ P.inv1g }) interchange
      where
      module P = GroupTheory (π'Gr 28 (S₊∙ 18))
      q : y ≡ 1π' 29
      q = sym (Post.natural 17 9 6 f 11 ∣ g ∣₂)
        ∙ cong (fst (iterate 17 6 11)) z ∙ pres1 (snd (iterate 17 6 11))

ν₂₆ = raise 9 6 19 (ν 2)

abstract
  product : (e : S₊∙ 18 →∙ S₊∙ 10) → ∣ e ∣₂ ≡ ε →
    ∣ raise 17 9 8 e ∘∙ ν₂₆ ∣₂ ≡ 1π' 29
  product e p = Mixed.reverse-zero (ν 2) e
    (cong (fst (π'∘∙Hom 17 (ν 2))) p ∙ NuEpsilon.product)
