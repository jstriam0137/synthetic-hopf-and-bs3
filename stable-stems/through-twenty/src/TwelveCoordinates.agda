{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module TwelveCoordinates where

-- The two axes in a group with coordinates C₂ × C₂ × C₃.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (secEq; retEq)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Fin.Base using (fzero)
open import Cubical.Data.Sigma using (≡-×)
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.Group.DirProd using (DirProd)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_; ℤ/2-elim)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; rUnitℤ·)
open import StemSeven.TorsionTransfer using (inverse; two)
open import StemThree.TwoPrimaryReadout using (multiply)
open import StemSeven.Cyclic120 using (module Chart)
open import ThreeByThree using (send; Period)
open import SplitKernel public using (C₂; Klein)
open IsGroupHom

C₃ = ℤGroup/ 3
Y₀ = DirProd C₂ (DirProd C₂ C₃)
private
  binary : GroupHom Klein Y₀
  binary = (λ { (i , j) → i , j , fzero }) , makeIsGroupHom (λ _ _ → refl)
  ternary : GroupHom C₃ Y₀
  ternary = (λ k → fzero , fzero , k) , makeIsGroupHom (λ _ _ → refl)
  bit : (x : fst C₂) → Period 2 C₂ x
  bit = ℤ/2-elim {A = Period 2 C₂} refl refl
  pair : (x : fst Klein) → Period 2 Klein x
  pair (i , j) = ≡-× (bit i) (bit j)
  six : (x : fst Y₀) → Period 6 Y₀ x
  six (i , j , k) = ≡-× (b i) (≡-× (b j)
    (multiply C₃ k 2 3 ∙ cong (pos 2 ℤ[ C₃ ]·_) (Chart.period 2 C₃ idGroupEquiv k) ∙ rUnitℤ· C₃ (pos 2)))
    where
    b : (t : fst C₂) → Period 6 C₂ t
    b t = multiply C₂ t 3 2 ∙ cong (pos 3 ℤ[ C₂ ]·_) (bit t) ∙ rUnitℤ· C₂ (pos 3)

module At {Y : Group₀} (e : GroupEquiv Y₀ Y) where
  private
    module A = GroupStr (snd Y)
    f = GroupEquiv→GroupHom e
    g = GroupEquiv→GroupHom (invGroupEquiv e)
  i = compGroupHom binary f
  j = compGroupHom ternary f
  abstract
    exponent : (x : fst Y) → Period 6 Y x
    exponent x = cong (pos 6 ℤ[ Y ]·_) (sym (secEq (fst e) x))
      ∙ send {n = 6} f (fst g x) (six (fst g x))

    mono-two : isInjective i
    mono-two x r = ≡-× (cong fst p) (cong (λ y → fst (snd y)) p)
      where
      p : fst binary x ≡ GroupStr.1g (snd Y₀)
      p = sym (retEq (fst e) (fst binary x)) ∙ cong (fst g) r ∙ pres1 (snd g)

    mono-three : isInjective j
    mono-three x r = cong (λ y → snd (snd y))
      (sym (retEq (fst e) (fst ternary x)) ∙ cong (fst g) r ∙ pres1 (snd g))

    two-axis : (x : fst Y) → Period 4 Y x → Σ[ l ∈ fst Klein ] fst i l ≡ x
    two-axis x r = (fst v , fst (snd v)) ,
      cong (fst f) (≡-× refl (≡-× refl (sym t))) ∙ secEq (fst e) x
      where
      v : fst Y₀
      v = fst g x
      k : fst C₃
      k = snd (snd v)
      t : k ≡ fzero
      t = sym (snd (inverse 3 4 1 1 refl) C₃ k (Chart.period 2 C₃ idGroupEquiv k))
        ∙ GroupStr.·IdR (snd C₃) _ ∙ cong (λ y → snd (snd y)) (send {n = 4} g x r)

    three-axis : (x : fst Y) → Period 15 Y x → Σ[ k ∈ fst C₃ ] fst j k ≡ x
    three-axis x r = snd (snd v) , cong (fst f)
      (≡-× (sym (cancel (fst v) (cong fst t))) (≡-× (sym (cancel (fst (snd v)) (cong (λ y → fst (snd y)) t))) refl))
      ∙ secEq (fst e) x
      where
      v : fst Y₀
      v = fst g x
      t : Period 15 Y₀ v
      t = send {n = 15} g x r
      cancel : (a : fst C₂) → Period 15 C₂ a → a ≡ fzero
      cancel a p = sym (snd (inverse 2 15 1 7 refl) C₂ a (bit a)) ∙ GroupStr.·IdR (snd C₂) _ ∙ p

    triple : (x : fst Y) → Σ[ l ∈ fst Klein ] fst i l ≡ pos 3 ℤ[ Y ]· x
    triple x = two-axis (pos 3 ℤ[ Y ]· x) (sym (multiply Y x 4 3)
      ∙ multiply Y x 2 6 ∙ cong (pos 2 ℤ[ Y ]·_) (exponent x) ∙ rUnitℤ· Y (pos 2))

    line : (l : fst Klein) → Period 2 Y (fst i l)
    line l = send {n = 2} i l (pair l)
    third : (k : fst C₃) → Period 3 Y (fst j k)
    third k = send {n = 3} j k (Chart.period 2 C₃ idGroupEquiv k)
