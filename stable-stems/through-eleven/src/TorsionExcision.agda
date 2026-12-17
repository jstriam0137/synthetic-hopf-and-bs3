{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module TorsionExcision where

-- In the injectivity range of the gap map, a torsion class in
-- the kernel lifts to the cofiber with a prescribed multiple.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (fiber)
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.Isomorphism using (Iso; isoToIsEquiv)
open import Cubical.Foundations.GroupoidLaws using (rUnit)
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Sigma using (_×_; ΣPathP)
open import Cubical.Data.Unit using (Unit; tt)
import Cubical.HITs.Pushout as P
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.BlakersMassey using (module BlakersMassey□)
open import Cubical.Homotopy.Group.Base using (π'Gr; π'; 1π'; π'∘∙Hom)
open import Cubical.Homotopy.Group.LES using (module π'LES)
open import Cubical.Algebra.Group.Morphisms using (isInKer; isInIm; IsGroupHom; isInjective)
open import HopfKernel.AttachmentKernel using (post-injective)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)

module Attachment (n a b : ℕ) (range : a + b ≡ suc n + 2)
    {A Z : Pointed₀} (cA : isConnected (suc a) (typ A))
    (h : A →∙ Z) (ch : isConnectedFun (suc b) (fst h)) where
  Y : Pointed₀
  Y = P.cofib (fst h) , P.inl tt
  j : Z →∙ Y
  j = P.inr , sym (cong P.inr (snd h)) ∙ sym (P.push (pt A))

  private
    module L = π'LES j
    module BM = BlakersMassey□ (λ _ → tt) (fst h) a b
      (isConnected→isConnectedFun _ cA) ch

    reverse : Iso (Σ (Unit × typ Z) BM.PushoutPath×) (typ L.fib)
    Iso.fun reverse ((tt , z) , p) = z , sym p
    Iso.inv reverse (z , p) = (tt , z) , sym p
    Iso.sec reverse _ = refl
    Iso.ret reverse _ = refl

    gap : A →∙ L.fib
    fst gap = Iso.fun reverse ∘ BM.toPullback
    snd gap = ΣPathP (snd h , compPath-filler' (sym (cong P.inr (snd h))) (sym (P.push (pt A))))

    mono : isInjective (π'∘∙Hom n gap)
    mono = post-injective n gap (subst (λ k → isConnectedFun k (fst gap)) range
      (isConnectedComp _ _ _ (isEquiv→isConnected _ (isoToIsEquiv reverse) _)
        BM.isConnected-toPullback))

    agrees : (x : π' (suc n) A) →
      fst (L.fib→A n) (fst (π'∘∙Hom n gap) x) ≡ fst (π'∘∙Hom n h) x
    agrees = ST.elim (λ _ → ST.isSetPathImplicit) λ g → cong ST.∣_∣₂
      (sym (∘∙-assoc (fst , refl) gap g) ∙ cong (_∘∙ g) (ΣPathP (refl , sym (rUnit (snd h)))))

    B = π'Gr (suc n) Y
    D = π'Gr n L.fib
    g = π'∘∙Hom n gap
    δ = L.B→fib n

  abstract
    reflect : (k : ℕ) → ((y : fst B) →
      isInIm (L.A→B (suc n)) (pos k ℤ[ B ]· y) → y ≡ 1π' (suc (suc n))) →
      (x : π' (suc n) A) → pos k ℤ[ π'Gr n A ]· x ≡ 1π' (suc n) →
      isInKer (π'∘∙Hom n h) x → x ≡ 1π' (suc n)
    reflect k test x period killed = mono x (T.rec (ST.squash₂ _ _) descend
      (L.Ker-fib→A⊂Im-B→fib n _ (agrees x ∙ killed)))
      where
      descend : fiber (fst δ) (fst g x) → fst g x ≡ 1π' (suc n)
      descend (y , p) = sym p ∙ cong (fst δ) (test y (L.Ker-B→fib⊂Im-A→B n _
        (homPresℤ· δ y (pos k) ∙ cong (pos k ℤ[ D ]·_) p
          ∙ sym (homPresℤ· g x (pos k)) ∙ cong (fst g) period ∙ IsGroupHom.pres1 (snd g))))
        ∙ IsGroupHom.pres1 (snd δ)
