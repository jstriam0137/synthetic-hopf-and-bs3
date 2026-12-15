{-# OPTIONS --safe --cubical --guardedness --syntactic-equality=1 --lossy-unification #-}
module LoopSquare where

-- A finite mod-two test via the fibre of doubling on a loop space.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous
open import Cubical.Foundations.GroupoidLaws using (rUnit; lUnit)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.HITs.Sn using (S₊∙)
import Cubical.HITs.SetTruncation as S
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom; π'Gr≅πGr; GrIso-πΩ-π)
open import Cubical.Homotopy.Group.LES using (module π'LES)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupIso)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupIso; invGroupIso; GroupIso→GroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; distrℤ·)
open IsGroupHom

module On (A : Pointed₀) where
  L = Ω A
  square : L →∙ L
  square = (λ x → x ∙ x) , sym (rUnit refl)

  module Q = π'LES square
  W : Pointed₀
  W = Q.fib

  private
    P : Pointed₀
    P = (typ L × typ L) , (refl , refl)
    μ : P →∙ L
    μ = (λ x → fst x ∙ snd x) , sym (rUnit refl)

    module Products (n : ℕ) where
      D = S₊∙ (suc n)
      H = π'Gr n L
      K = π'Gr n P
      module H = GroupStr (snd H)
      module K = GroupStr (snd K)
      p = π'∘∙Hom {A = P} {B = L} n (fst , refl)
      q = π'∘∙Hom {A = P} {B = L} n (snd , refl)
      m = π'∘∙Hom n μ

      pair : fst H → fst H → fst K
      pair = S.rec2 K.is-set λ f g →
        S.∣ (λ x → fst f x , fst g x) , (λ i → snd f i , snd g i) ∣₂

      abstract
        recover : (y : fst K) → pair (fst p y) (fst q y) ≡ y
        recover = S.elim (λ _ → S.isSetPathImplicit) λ g → cong S.∣_∣₂
          (→∙Homogeneous≡ (isHomogeneousProd (isHomogeneousPath _ _) (isHomogeneousPath _ _)) refl)

        law : (f : D →∙ L) → fst (Q.A→B n) S.∣ f ∣₂ ≡
          pos 2 ℤ[ H ]· S.∣ f ∣₂
        law f = same {u = square ∘∙ f}
          {v = μ ∘∙ ((λ t → fst f t , fst f t) , (λ i → snd f i , snd f i))} refl
          ∙ cong (fst m) (sym decompose) ∙ pres· (snd m) a b
          ∙ cong₂ H._·_ left (right ∙ sym (H.·IdR _))
          where
          x : fst H
          x = S.∣ f ∣₂
          a : fst K
          a = S.∣ (λ t → fst f t , refl) , (λ i → snd f i , refl) ∣₂
          b : fst K
          b = S.∣ (λ t → refl , fst f t) , (λ i → refl , snd f i) ∣₂
          same : {u v : D →∙ L} → fst u ≡ fst v → S.∣ u ∣₂ ≡ S.∣ v ∣₂
          same e = cong S.∣_∣₂ (→∙Homogeneous≡ (isHomogeneousPath _ _) e)
          left : fst m a ≡ x
          left = same (funExt λ t → sym (rUnit (fst f t)))
          right : fst m b ≡ x
          right = same (funExt λ t → sym (lUnit (fst f t)))
          decompose : a K.· b ≡ pair x x
          decompose = sym (recover _) ∙ cong₂ pair
            (pres· (snd p) a b ∙ cong₂ H._·_ (same refl) (same refl) ∙ H.·IdR x)
            (pres· (snd q) a b ∙ cong₂ H._·_ (same refl) (same refl) ∙ H.·IdL x)

  abstract
    doubles : (n : ℕ) (x : fst (π'Gr n L)) →
      fst (Q.A→B n) x ≡ pos 2 ℤ[ π'Gr n L ]· x
    doubles n = S.elim (λ _ → S.isSetPathImplicit) (Products.law n)

  private
   abstract
    shift : GroupIso (π'Gr 7 L) (π'Gr 8 A)
    shift = compGroupIso (π'Gr≅πGr 7 L) (compGroupIso
      (GrIso-πΩ-π {A = A} 7) (invGroupIso (π'Gr≅πGr 8 A)))

  module _ where
    halves : isContr (fst (π'Gr 6 W)) → (x : fst (π'Gr 8 A)) →
      T.∥ Σ[ v ∈ fst (π'Gr 8 A) ] pos 2 ℤ[ π'Gr 8 A ]· v ≡ x ∥₁
    halves c x = T.map (λ { (v , e) → fst h v ,
      sym (homPresℤ· h v (pos 2)) ∙ cong (fst h) (sym (doubles 7 v) ∙ e) ∙ Iso.sec (fst shift) x })
      (Q.Ker-B→fib⊂Im-A→B 6 (Iso.inv (fst shift) x) (isContr→isProp c _ _))
      where
      h = GroupIso→GroupHom shift

    exponent : (n : ℕ) (x : fst (π'Gr n W)) →
      pos 4 ℤ[ π'Gr n W ]· x ≡ GroupStr.1g (snd (π'Gr n W))
    exponent n x = distrℤ· K x (pos 2) (pos 2) ∙ T.rec (M.is-set _ _)
      (λ { (v , e) → cong₂ M._·_ (sym e) (sym e)
        ∙ cong (fst d v M.·_) (sym (M.·IdR _))
        ∙ sym (homPresℤ· d v (pos 2))
        ∙ cong (fst d) (sym (doubles (suc n) v))
        ∙ Q.Im-A→B⊂Ker-B→fib n _ T.∣ v , refl ∣₁ })
      (Q.Ker-fib→A⊂Im-B→fib n (pos 2 ℤ[ K ]· x)
        (homPresℤ· i x (pos 2) ∙ sym (doubles n (fst i x))
          ∙ Q.Im-fib→A⊂Ker-A→B n (fst i x) T.∣ x , refl ∣₁))
      where
      K = π'Gr n W
      module M = GroupStr (snd K)
      i = Q.fib→A n
      d = Q.B→fib n
