{-# OPTIONS --safe --cubical --guardedness --syntactic-equality=1 --lossy-unification #-}
module LoopMultiple where

-- The fibre of multiplication by m on a loop space has exponent
-- dividing m². Its vanishing detects division and cancellation in π.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous
open import Cubical.Foundations.GroupoidLaws using (rUnit; lUnit)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Nat using (ℕ; suc; zero; _·_)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.HITs.Sn using (S₊∙)
import Cubical.HITs.SetTruncation as S
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom; π'Gr≅πGr; GrIso-πΩ-π)
open import Cubical.Homotopy.Group.LES using (module π'LES)
open import Cubical.Algebra.Group.Base using (GroupStr; Group₀)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupIso; GroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupIso; invGroupIso; GroupIso→GroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; distrℤ·)
open IsGroupHom

open import StemThree.TwoPrimaryReadout using (multiply)

module On (A : Pointed₀) where
  L = Ω A
  pow : ℕ → L →∙ L
  pow zero = const∙ _ _
  fst (pow (suc k)) x = x ∙ fst (pow k) x
  snd (pow (suc k)) = cong (refl ∙_) (snd (pow k)) ∙ sym (rUnit refl)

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

        law : (k : ℕ) (f : D →∙ L) → fst (π'LES.A→B (pow k) n) S.∣ f ∣₂ ≡
          pos k ℤ[ H ]· S.∣ f ∣₂
        law zero f = cong S.∣_∣₂ (→∙Homogeneous≡ (isHomogeneousPath _ _) refl)
        law (suc k) f = same {u = pow (suc k) ∘∙ f}
          {v = μ ∘∙ ((λ t → fst f t , fst g t) , (λ i → snd f i , snd g i))} refl
          ∙ cong (fst m) (sym decompose) ∙ pres· (snd m) a b
          ∙ cong₂ H._·_ left (right ∙ law k f)
          where
          g : D →∙ L
          g = pow k ∘∙ f
          x y : fst H
          x = S.∣ f ∣₂
          y = S.∣ g ∣₂
          a : fst K
          a = S.∣ (λ t → fst f t , refl) , (λ i → snd f i , refl) ∣₂
          b : fst K
          b = S.∣ (λ t → refl , fst g t) , (λ i → refl , snd g i) ∣₂
          same : {u v : D →∙ L} → fst u ≡ fst v → S.∣ u ∣₂ ≡ S.∣ v ∣₂
          same e = cong S.∣_∣₂ (→∙Homogeneous≡ (isHomogeneousPath _ _) e)
          left : fst m a ≡ x
          left = same (funExt λ t → sym (rUnit (fst f t)))
          right : fst m b ≡ y
          right = same (funExt λ t → sym (lUnit (fst g t)))
          decompose : a K.· b ≡ pair x y
          decompose = sym (recover _) ∙ cong₂ pair
            (pres· (snd p) a b ∙ cong₂ H._·_ (same refl) (same refl) ∙ H.·IdR x)
            (pres· (snd q) a b ∙ cong₂ H._·_ (same refl) (same refl) ∙ H.·IdL y)

  module By (k : ℕ) where
    module Q = π'LES (pow k)
    W = Q.fib

    abstract
      action : (n : ℕ) (x : fst (π'Gr n L)) →
        fst (Q.A→B n) x ≡ pos k ℤ[ π'Gr n L ]· x
      action n = S.elim (λ _ → S.isSetPathImplicit) (Products.law n k)

      exponent : (n : ℕ) (x : fst (π'Gr n W)) →
        pos (k · k) ℤ[ π'Gr n W ]· x ≡ GroupStr.1g (snd (π'Gr n W))
      exponent n x = multiply K x k k ∙ T.rec (M.is-set _ _)
        (λ { (v , e) → cong (pos k ℤ[ K ]·_) (sym e)
          ∙ sym (homPresℤ· d v (pos k))
          ∙ cong (fst d) (sym (action (suc n) v))
          ∙ Q.Im-A→B⊂Ker-B→fib n _ T.∣ v , refl ∣₁ })
        (Q.Ker-fib→A⊂Im-B→fib n (pos k ℤ[ K ]· x)
          (homPresℤ· i x (pos k) ∙ sym (action n (fst i x))
            ∙ Q.Im-fib→A⊂Ker-A→B n (fst i x) T.∣ x , refl ∣₁))
        where
        K : Group₀
        K = π'Gr n W
        module M = GroupStr (snd K)
        i : GroupHom K (π'Gr n L)
        i = Q.fib→A n
        d : GroupHom (π'Gr (suc n) L) K
        d = Q.B→fib n

    module At (n : ℕ) where
      private
        shift : GroupIso (π'Gr (suc n) L) (π'Gr (suc (suc n)) A)
        shift = compGroupIso (π'Gr≅πGr (suc n) L) (compGroupIso
          (GrIso-πΩ-π {A = A} (suc n)) (invGroupIso (π'Gr≅πGr (suc (suc n)) A)))
        h = GroupIso→GroupHom shift
        g = GroupIso→GroupHom (invGroupIso shift)
        G = π'Gr (suc (suc n)) A
        module M = GroupStr (snd G)
      abstract
        divide : isContr (fst (π'Gr n W)) → (x : fst G) →
          T.∥ Σ[ v ∈ fst G ] pos k ℤ[ G ]· v ≡ x ∥₁
        divide c x = T.map (λ { (v , e) → fst h v ,
          sym (homPresℤ· h v (pos k)) ∙ cong (fst h) (sym (action (suc n) v) ∙ e) ∙ Iso.sec (fst shift) x })
          (Q.Ker-B→fib⊂Im-A→B n (fst g x) (isContr→isProp c _ _))

        cancel : isContr (fst (π'Gr (suc n) W)) → (x : fst G) →
          pos k ℤ[ G ]· x ≡ M.1g → x ≡ M.1g
        cancel c x p = sym (Iso.sec (fst shift) x)
          ∙ cong (fst h) (T.rec (S.squash₂ _ _) (λ { (v , e) →
            sym e ∙ cong (fst i) (isContr→isProp c v _) ∙ pres1 (snd i) })
            (Q.Ker-A→B⊂Im-fib→A (suc n) (fst g x)
              (action (suc n) _ ∙ sym (homPresℤ· g x (pos k)) ∙ cong (fst g) p ∙ pres1 (snd g))))
          ∙ pres1 (snd h)
          where
          i : GroupHom (π'Gr (suc n) W) (π'Gr (suc n) L)
          i = Q.fib→A (suc n)
