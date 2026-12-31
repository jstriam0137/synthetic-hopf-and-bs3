{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module BinarySeparation where

-- Finite-family rank-nullity for elementary binary groups, with an
-- arbitrary codomain. Only the displayed coordinates are decidable.
-- No test for membership in an image or equality in the codomain
-- is used, even to determine how many labels to spend on the kernel.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Data.Nat using (ℕ; ·-assoc; ·-comm) renaming (_·_ to _*_)
open import Cubical.Data.Fin.Base using (Fin; fzero; fone; any?)
open import Cubical.Data.Fin.Properties using (discreteFin)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Data.Unit using (tt)
import Cubical.Data.Empty as Empty
open import Cubical.Relation.Nullary using (yes; no; ¬_; Dec)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Base using (GroupStr; Group₀)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_; ℤ/2-elim)
open import Cubical.Algebra.Group.Subgroup using (kerGroup)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupHom; isInKer)
open import Cubical.Algebra.Group.MorphismProperties using (makeIsGroupHom; compGroupHom)
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open import StemThree.FiniteFamilyBound using (ImageBound; Labels; pair-label; pair-label-injective; image-via)
open import StemThree.GroupImageBound using (extension)
open IsGroupHom

Bit = ℤGroup/ 2

include : {C : Group₀} (q : GroupHom C Bit) → GroupHom (kerGroup q) C
include q = fst , makeIsGroupHom (λ _ _ → refl)

Split : {C H : Group₀} {l : ℕ} (n : ℕ) (δ : GroupHom C H) (f : Fin l → fst C) → Type
Split n δ f = Σ[ r ∈ ℕ ] Σ[ v ∈ ℕ ] (r * v ≡ n) × Labels r f × ImageBound v (fst δ)

private
  module B = GroupStr (snd Bit)
  two : (x : Fin 2) → ¬ (x ≡ fzero) → x ≡ fone
  two = ℤ/2-elim {A = λ x → ¬ (x ≡ fzero) → x ≡ fone}
    (λ h → Empty.rec (h refl)) (λ _ → refl)

  swap : (r v : ℕ) → r * (2 * v) ≡ 2 * (r * v)
  swap r v = ·-assoc r 2 v ∙ cong (_* v) (·-comm r 2) ∙ sym (·-assoc 2 r v)

module Pivot {C H : Group₀} (δ : GroupHom C H) (q : GroupHom C Bit)
    (w : fst C) (one : fst q w ≡ fone) (zero : isInKer δ w) where
  private
    module A = GroupStr (snd C)
    module Z = GroupStr (snd H)

    correct : (x : fst C) → fst q x ≡ fone → isInKer q (x A.· A.inv w)
    correct x p = pres· (snd q) x _ ∙ cong₂ B._·_ (p ∙ sym one) (presinv (snd q) w)
      ∙ B.·InvR _

    drop : (x : fst C) (i : Fin 2) → fst q x ≡ i → fst (kerGroup q)
    drop x (0 , tt) p = x , p
    drop x (1 , tt) p = (x A.· A.inv w) , correct x p

  clear : fst C → fst (kerGroup q)
  clear x = drop x (fst q x) refl

  private
    read : (x : fst C) (i : Fin 2) (p : fst q x ≡ i) → fst δ (fst (drop x i p)) ≡ fst δ x
    read x (0 , tt) p = refl
    read x (1 , tt) p = pres· (snd δ) x _ ∙ cong (fst δ x Z.·_)
      (presinv (snd δ) w ∙ cong Z.inv zero ∙ GroupTheory.inv1g H) ∙ Z.·IdR _

    recover : (x y : fst C) (i : Fin 2) (p : fst q x ≡ i) (t : fst q y ≡ i) →
      fst (drop x i p) ≡ fst (drop y i t) → x ≡ y
    recover x y (0 , tt) p t h = h
    recover x y (1 , tt) p t h = GroupTheory.·CancelR C (A.inv w) h

  abstract
    same : (x : fst C) → fst δ (fst (clear x)) ≡ fst δ x
    same x = read x (fst q x) refl

    restore : (x y : fst C) → fst q x ≡ fst q y → clear x ≡ clear y → x ≡ y
    restore x y p h = recover x y (fst q y) p refl
      (sym (λ i → fst (drop x (p i) (λ j → p (i ∧ j)))) ∙ cong fst h)

    finish : {n l : ℕ} (f : Fin l → fst C) →
      Split n (compGroupHom (include q) δ) (clear ∘ f) → Split (2 * n) δ f
    finish f (r , v , e , (label , ctrl) , rest) = 2 * r , v ,
      sym (·-assoc 2 r v) ∙ cong (2 *_) e ,
      ((λ i → pair-label (fst q (f i) , label i)) , λ i j t →
        let p = pair-label-injective t in restore (f i) (f j) (cong fst p) (ctrl i j (cong snd p))) ,
      image-via (fst δ) (fst δ ∘ fst {B = isInKer q})
        (λ x → T.∣ clear x , same x ∣₁) rest

Coordinates : ℕ → Group₀ → Type₁
Coordinates n C = {l : ℕ} {H : Group₀} →
    (δ : GroupHom C H) (f : Fin l → fst C) → ((i : Fin l) → isInKer δ (f i)) →
    Split n δ f

-- Spend one coordinate on the chosen finite family if it is
-- occupied, and on the image of δ otherwise.
abstract
  point : {C : Group₀} → isProp (fst C) → Coordinates 1 C
  point p δ f h = 1 , 1 , refl ,
    ((λ _ → fzero) , λ _ _ _ → p _ _) ,
    λ _ _ → T.∣ (λ _ → fzero) , (λ _ _ _ → cong (fst δ) (p _ _)) ∣₁

private
  absent : (i : Fin 2) → ¬ (i ≡ fone) → i ≡ fzero
  absent (0 , tt) p = refl
  absent (1 , tt) p = Empty.rec (p refl)

module Step {n l : ℕ} {C H : Group₀} (q : GroupHom C Bit)
    (previous : Coordinates n (kerGroup q)) (δ : GroupHom C H)
    (f : Fin l → fst C) (h : (i : Fin l) → isInKer δ (f i)) where
  private
    d : GroupHom (kerGroup q) H
    d = compGroupHom (include q) δ

    unused : (p : (i : Fin l) → isInKer q (f i)) →
      Split n d (λ i → f i , p i) → Split (2 * n) δ f
    unused p (r , v , e , (label , ctrl) , rest) = r , 2 * v ,
      swap r v ∙ cong (2 *_) e , (label , λ i j t → cong fst (ctrl i j t)) ,
      extension δ q {m = 2} {n = v} (λ l u → T.∣ fst q ∘ u , (λ i j p → p) ∣₁) rest

  abstract
    choose : Dec (Σ[ i ∈ Fin l ] fst q (f i) ≡ fone) → Split (2 * n) δ f
    choose (yes (i , t)) = P.finish f
      (previous d (P.clear ∘ f) (λ j → P.same (f j) ∙ h j))
      where module P = Pivot δ q (f i) t (h i)
    choose (no none) = unused p (previous d (λ i → f i , p i) h)
      where
      p : (i : Fin l) → isInKer q (f i)
      p i = absent (fst q (f i)) λ t → none (i , t)

abstract
  bit : {n : ℕ} {C : Group₀} → (q : GroupHom C Bit) →
    Coordinates n (kerGroup q) → Coordinates (2 * n) C
  bit {n} q previous {l} δ f h =
    Step.choose {n} {l} q previous δ f h (any? {n = l} (λ i → discreteFin (fst q (f i)) fone))
