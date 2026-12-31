{-# OPTIONS --safe --cubical --guardedness #-}
module ProjectedBinarySplit where

-- Splitting off the order-two point of a cyclic group of order six.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (invEq; secEq)
open import Cubical.Data.Sum.Base using (_⊎_; inl; inr)
open import Cubical.Data.Nat.Base using (suc)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Int.Base using (pos)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Base using (GroupStr; Group₀)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties using (GroupEquiv→GroupHom)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import StemSeven.TorsionTransfer using (Comm)
open import ThreeByThree using (Period)
import EvenResidual
import ProductLift
open import StemThree.CyclicPower using (module Generated)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤ/2-elim)
open import Cubical.Data.Nat.Properties using (snotz)
open import Cubical.Foundations.Equiv using (retEq)
open import Cubical.Algebra.Group.DirProd using (DirProd)
import Cubical.Data.Empty as Empty
open IsGroupHom

C₆ = ℤGroup/ 6

private
  split : (x : fst C₆) →
    (pos 3 ℤ[ C₆ ]· x ≡ (0 , tt)) ⊎ (pos 3 ℤ[ C₆ ]· x ≡ (3 , tt))
  split (0 , tt) = inl refl
  split (1 , tt) = inr refl
  split (2 , tt) = inl refl
  split (3 , tt) = inr refl
  split (4 , tt) = inl refl
  split (5 , tt) = inr refl
  split (suc (suc (suc (suc (suc (suc k))))) , ())

module At {G Y : Group₀} (c : Comm G) (d : GroupHom G Y)
  (e : GroupEquiv C₆ Y) (v : fst G) (t : Period 2 G v)
  (q : fst d v ≡ fst (fst e) (3 , tt)) where
  module A = GroupStr (snd G)
  module B = GroupStr (snd Y)
  C₂ = ℤGroup/ 2
  line = Generated.hom G v 1 t
  out = compGroupHom line d
  private
    f = GroupEquiv→GroupHom e
    abstract
      read : (x : fst G) → (isInKer d (pos 3 ℤ[ G ]· x)) ⊎
        (fst d (pos 3 ℤ[ G ]· x) ≡ fst d v)
      read x = let y = invEq (fst e) (fst d x) in
        value (pos 3 ℤ[ C₆ ]· y)
          (homPresℤ· d x (pos 3) ∙ cong (pos 3 ℤ[ Y ]·_) (sym (secEq (fst e) (fst d x)))
            ∙ sym (homPresℤ· f y (pos 3))) (split y)
        where
        value : (w : fst C₆) → fst d (pos 3 ℤ[ G ]· x) ≡ fst f w →
          (w ≡ (0 , tt)) ⊎ (w ≡ (3 , tt)) →
          (isInKer d (pos 3 ℤ[ G ]· x)) ⊎ (fst d (pos 3 ℤ[ G ]· x) ≡ fst d v)
        value w p (inl a) = inl (p ∙ cong (fst f) a ∙ pres1 (snd f))
        value w p (inr a) = inr (p ∙ cong (fst f) a ∙ sym q)

  abstract
    mark : fst out (1 , tt) ≡ fst (fst e) (3 , tt)
    mark = cong (fst d) (A.·IdR v) ∙ q

    monic : isInjective out
    monic = ℤ/2-elim {A = λ i → isInKer out i → i ≡ (0 , tt)}
      (λ _ → refl) (λ p → Empty.rec (snotz (cong fst
        (sym (retEq (fst e) (3 , tt)) ∙ cong (invEq (fst e))
          (sym mark ∙ p ∙ sym (pres1 (snd e))) ∙ retEq (fst e) (0 , tt)))))

    cover : (x : fst G) → Period 2 G x → isInIm out (fst d x)
    cover x p = let r = cong (fst d) (cong (x A.·_) p ∙ A.·IdR x) in
      T.∣ choose (pos 3 ℤ[ G ]· x) r (read x) ∣₁
      where
      choose : (a : fst G) → fst d a ≡ fst d x → isInKer d a ⊎ (fst d a ≡ fst d v) →
        Σ[ i ∈ fst C₂ ] fst out i ≡ fst d x
      choose a r (inl z) = (0 , tt) , pres1 (snd out) ∙ sym z ∙ r
      choose a r (inr z) = (1 , tt) , mark ∙ sym q ∙ sym z ∙ r

  module With {K : Group₀} (exp : (x : fst G) → Period 2 G x) (k : GroupHom K G)
    (mono : isInjective k) (kill : (u : fst K) → isInKer d (fst k u))
    (exact : (x : fst G) → isInKer d x → isInIm k x) where
    module S = ProductLift.Split c d line k monic mono kill exact (λ x → cover x (exp x))
    chart : GroupEquiv (DirProd C₂ K) G
    chart = S.chart
    abstract
      at-one : fst (fst chart) ((1 , tt) , GroupStr.1g (snd K)) ≡ v
      at-one = cong₂ A._·_ (A.·IdR v) (pres1 (snd k)) ∙ A.·IdR v
      at-zero : (a : fst K) → fst (fst chart) ((0 , tt) , a) ≡ fst k a
      at-zero a = cong (A._· fst k a) (pres1 (snd line)) ∙ A.·IdL _
