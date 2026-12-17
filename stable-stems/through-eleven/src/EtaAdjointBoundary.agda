{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module EtaAdjointBoundary where

-- With a loop space as target, the boundary has degree minus two.
-- A doubly suspended right factor passes through without a sign.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Properties using (pre∘∙equiv)
open import Cubical.Foundations.Isomorphism using (Iso; compIso)
open import Cubical.Foundations.GroupoidLaws using (rUnit)
open import Cubical.Data.Sigma using (ΣPathP)
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.HITs.Sn using (S₊∙)
open import Cubical.HITs.Susp using (north; south; merid; ΩSuspAdjointIso)
import Cubical.HITs.SetTruncation as S
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'∘∙Hom)
open import Cubical.Homotopy.Group.LES using (module π'LES)
open import Cubical.Homotopy.Group.SuspensionMap using (suspMap)
open import Cubical.Algebra.Group.Morphisms using (GroupHom; IsGroupHom; isInIm; isInKer)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom; GroupIso→GroupHom)
open import HopfInvariantOne.Geometry.FiberSequence using (module FiberSequence)
import StemSeven.EtaPre as P
import AdditiveAdjunction as A

private
  adj : (X : Pointed₀) (n : ℕ) → GroupHom (π'Gr (suc n) X) (π'Gr n (Ω X))
  adj = λ X n → GroupIso→GroupHom (A.On.At.adj X n)

module With {m n : ℕ} (β : S₊∙ (suc m) →∙ S₊∙ (suc n)) (X : Pointed₀) where
  private
    Eβ = suspMap m β
    a = S.setTruncIso (ΩSuspAdjointIso {A = S₊∙ (suc n)} {B = X})
    b = S.setTruncIso (ΩSuspAdjointIso {A = S₊∙ (suc m)} {B = X})
    abstract
      up : (x : π' (suc n) (Ω X)) →
        S.map (_∘∙ Eβ) (Iso.fun a x) ≡ Iso.fun b (S.map (_∘∙ β) x)
      up = S.elim (λ _ → S.isSetPathImplicit) λ f → cong S.∣_∣₂
        (cong (Iso.fun (ΩSuspAdjointIso {A = S₊∙ (suc n)} {B = X}) f ∘∙_) (sym (P.With.to-normal β))
          ∙ ΣPathP (funExt (λ { north → refl ; south → refl ; (merid x i) → refl })
            , sym (rUnit refl)))
  abstract
    down : (x : π' (suc (suc n)) X) →
      fst (adj X m) (S.map (_∘∙ Eβ) x) ≡ S.map (_∘∙ β) (fst (adj X n) x)
    down x = cong (Iso.inv b)
      (cong (S.map (_∘∙ Eβ)) (sym (Iso.sec a x)) ∙ up (Iso.inv a x)) ∙ Iso.ret b _

module On {Y X : Pointed₀} (h : Y →∙ Ω X) where
  module F = π'LES h
  private
    module V = FiberSequence h
    module D = π'LES V.inclusion
    e = invEquiv∙ V.fiber-loop-equiv
    stage : (n : ℕ) → GroupHom (π'Gr (suc (suc n)) X) (π'Gr n D.fib)
    stage = λ n → compGroupHom (adj X (suc n))
        (compGroupHom (adj (Ω X) n) (π'∘∙Hom n (≃∙map e)))
  δ : (n : ℕ) → GroupHom (π'Gr (suc (suc n)) X) (π'Gr n F.fib)
  δ = λ n → compGroupHom (stage n) (D.fib→A n)

  abstract
    zero : (n : ℕ) (x : π' (suc (suc (suc n))) X) →
      isInKer (F.fib→A n) (fst (δ n) x)
    zero n x = D.Im-fib→A⊂Ker-A→B n _ T.∣ fst (stage n) x , refl ∣₁

    exact : (n : ℕ) (x : π' (suc n) F.fib) →
      isInKer (F.fib→A n) x → isInIm (δ n) x
    exact n x p = T.map (λ { (z , r) → Iso.inv i z , cong (fst (D.fib→A n)) (Iso.sec i z) ∙ r })
      (D.Ker-A→B⊂Im-fib→A n x p)
      where
      i : Iso (π' (suc (suc (suc n))) X) (π' (suc n) D.fib)
      i = compIso (fst (A.On.At.adj X (suc n))) (compIso (fst (A.On.At.adj (Ω X) n))
        (S.setTruncIso (pre∘∙equiv {A = S₊∙ (suc n)} e)))

    natural : {m n : ℕ} (β : S₊∙ (suc m) →∙ S₊∙ (suc n))
      (x : π' (suc (suc (suc (suc n)))) X) →
      fst (δ (suc m)) (S.map (_∘∙ suspMap (suc (suc m)) (suspMap (suc m) (suspMap m β))) x)
        ≡ fst (P.With.At.by β F.fib) (fst (δ (suc n)) x)
    natural {m} {n} β x = cong (fst (D.fib→A (suc m)))
      (cong (fst (π'∘∙Hom (suc m) (≃∙map e)))
        (cong (fst (adj (Ω X) (suc m))) (With.down (suspMap (suc m) (suspMap m β)) X x)
         ∙ With.down (suspMap m β) (Ω X) _)
       ∙ P.With.commute β (≃∙map e) _)
      ∙ P.With.commute β {A = D.fib} {B = F.fib} (fst , refl) (fst (stage (suc n)) x)
