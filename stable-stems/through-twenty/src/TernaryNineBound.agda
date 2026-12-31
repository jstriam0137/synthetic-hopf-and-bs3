{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module TernaryNineBound where

-- The two C₃ coordinates of C₃ × C₂ and C₂ × C₂ × C₃ suffice
-- to label the subgroup of order dividing three.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Data.Nat using (_·_)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Sigma using (_×_; Σ≡Prop)
open import Cubical.Data.Fin.Base using (Fin)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
open import Cubical.Algebra.Group.ZAction using (homPresℤ·)
open import ThreeByThree using (send; Period)
open import StemThree.FiniteFamilyBound
open import RelativeMultiple using (Killed)
open IsGroupHom
open import Cubical.Foundations.Equiv using (invEq; retEq)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Sigma using (≡-×)
open import Cubical.Algebra.Group.Morphisms using (GroupEquiv)
open import Cubical.Algebra.Group.MorphismProperties using (GroupEquiv→GroupHom; invGroupEquiv)
open import Cubical.Algebra.Group.DirProd using (DirProd)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
open import PeriodCharts using (along; both; period)
open import SaturatedKernel using (Part)

C = ℤGroup/_
L = DirProd (C 3) (C 2)
R = DirProd (C 2) (DirProd (C 2) (C 3))

Separates : {A B D : Group₀} → GroupHom D A → GroupHom D B → Type₀
Separates {D = D} l r = (x y : fst D) → fst l x ≡ fst l y → fst r x ≡ fst r y → x ≡ y

private
  abstract
    drop : (u : fst (C 2)) → Period 3 (C 2) u → u ≡ (0 , tt)
    drop (0 , _) t = refl
    drop (1 , _) t = t
    drop (2 , ())

    left : (x y : fst L) → Period 3 L x → Period 3 L y → fst x ≡ fst y → x ≡ y
    left x y p q e = ≡-× e (drop (snd x) (cong snd p) ∙ sym (drop (snd y) (cong snd q)))

    right : (x y : fst R) → Period 3 R x → Period 3 R y → snd (snd x) ≡ snd (snd y) → x ≡ y
    right x y p q e = ≡-× (drop (fst x) (cong fst p) ∙ sym (drop (fst y) (cong fst q)))
      (≡-× (drop (fst (snd x)) (cong (fst ∘ snd) p) ∙ sym (drop (fst (snd y)) (cong (fst ∘ snd) q))) e)

module At {A B D : Group₀} (l : GroupHom D A) (r : GroupHom D B)
  (joint : Separates l r) (s : GroupEquiv L A) (t : GroupEquiv R B) where
  private
    u = compGroupHom l (GroupEquiv→GroupHom (invGroupEquiv s))
    v = compGroupHom r (GroupEquiv→GroupHom (invGroupEquiv t))
    tag : Part 3 D → Fin 3 × Fin 3
    tag z = fst (fst u (fst z)) , snd (snd (fst v (fst z)))
    abstract
      same : (x y : Part 3 D) → tag x ≡ tag y → x ≡ y
      same (x , p) (y , q) e = Σ≡Prop (λ _ → GroupStr.is-set (snd D) _ _) (joint x y
        (sym (retEq f _) ∙ cong (invEq f) (left _ _ (send u x p) (send u y q) (cong fst e)) ∙ retEq f _)
        (sym (retEq g _) ∙ cong (invEq g) (right _ _ (send v x p) (send v y q) (cong snd e)) ∙ retEq g _))
        where
        f : fst A Cubical.Foundations.Equiv.≃ fst L
        f = fst (invGroupEquiv s)
        g : fst B Cubical.Foundations.Equiv.≃ fst R
        g = fst (invGroupEquiv t)

  abstract
    bound : Bound 9 (Part 3 D)
    bound k a = T.∣ (λ i → pair-label (tag (a i))) ,
      (λ i j p → same _ _ (pair-label-injective {m = 3} {n = 3} p)) ∣₁

    period-six : Killed 6 D
    period-six x = joint _ _
      (homPresℤ· l x (pos 6) ∙ along 6 s (both 6 (period 2 2) (period 1 3)) _ ∙ sym (pres1 (snd l)))
      (homPresℤ· r x (pos 6) ∙ along 6 t (both 6 (period 1 3) (both 6 (period 1 3) (period 2 2))) _
        ∙ sym (pres1 (snd r)))
