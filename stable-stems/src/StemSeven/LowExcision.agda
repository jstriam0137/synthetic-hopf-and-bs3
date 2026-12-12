{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StemSeven.LowExcision where

-- For one cell, the collapse map detects classes up to the exponent
-- of the preceding stage in the excision range.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (fiber; invEq; retEq)
open import Cubical.Foundations.GroupoidLaws using (lUnit)
open import Cubical.Foundations.HLevels using (isPropΠ)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Nat.Order using (_≤_)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Sigma using (ΣPathP)
open import Cubical.Data.Unit using (tt)
open import Cubical.HITs.Sn using (S₊; S₊∙; ptSn; sphereConnected)
open import Cubical.HITs.Susp using (north)
import Cubical.HITs.Pushout as P
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.Truncation as Tr
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.BlakersMassey using (module BlakersMassey□)
open import Cubical.Homotopy.Group.Base
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import StemSeven.PairCollapse using (inc; collapse; module Under)
open import StemSeven.CircleExponents using (Exponent)
import SyntheticGeometry.Cellular.HomotopyDimension as Dim

module On (d m : ℕ) (B : Pointed₀) (a : S₊ (suc d) → typ B)
  (cb : isConnected (suc (suc m)) (typ B)) where
  C = P.cofib∙ a
  project : C →∙ S₊∙ (suc (suc d))
  project = collapse , refl

  private
    module BM = BlakersMassey□ (λ (_ : typ B) → tt) (inc a) (suc m) (suc d)
      (isConnected→isConnectedFun _ cb)
      (inrConnected _ (λ _ → tt) a (isConnected→isConnectedFun _ (sphereConnected (suc d))))

    e = Under.sphere a
    abstract
      raise : (x : typ C) → fst e (P.inl tt) ≡ collapse x →
        Path (P.cofib (inc a)) (P.inl tt) (P.inr x)
      raise x p = sym (retEq e _) ∙ cong (invEq e) (p ∙ sym (Under.law a x)) ∙ retEq e _

  module At (n k : ℕ) (r : suc (suc n) ≤ (suc m + suc d))
    (low : Exponent k (π'Gr n B)) where
    G = π'Gr n C
    H = π'Gr n (S₊∙ (suc (suc d)))
    send = π'∘∙Hom n project

    private
      abstract
        base : (b : typ B) → Exponent k (π'Gr n (typ B , b))
        base b x = Tr.rec (ST.squash₂ _ _) (λ q →
          subst (λ t → Exponent k (π'Gr n (typ B , t))) q low x)
          (fst (isConnectedPath 1 (isConnectedSubtr' m 2 cb) (pt B) b))

        via : (u : S₊∙ (suc n) →∙ C) → (z : S₊ (suc n) → typ B) →
          ((x : S₊ (suc n)) → P.inr (z x) ≡ fst u x) →
          pos k ℤ[ G ]· ST.∣ u ∣₂ ≡ 1π' (suc n)
        via u z h = let b = z (ptSn (suc n))
                        v = h (ptSn (suc n))
                        g : (typ B , b) →∙ C
                        g = P.inr , v ∙ snd u
                        t = π'∘∙Hom n g
                        q : g ∘∙ (z , refl) ≡ u
                        q = ΣPathP (funExt h , (sym (lUnit (v ∙ snd u)) ◁ λ i → compPath-filler' v (snd u) (~ i)))
                    in cong (pos k ℤ[ G ]·_) (sym (cong ST.∣_∣₂ q))
                      ∙ sym (homPresℤ· t ST.∣ (z , refl) ∣₂ (pos k))
                      ∙ cong (fst t) (base b ST.∣ (z , refl) ∣₂) ∙ IsGroupHom.pres1 (snd t)

        factor : (u : S₊∙ (suc n) →∙ C) →
          ((x : S₊ (suc n)) → Path (P.cofib (inc a)) (P.inl tt) (P.inr (fst u x))) →
          pos k ℤ[ G ]· ST.∣ u ∣₂ ≡ 1π' (suc n)
        factor u p = T.rec (ST.squash₂ _ _) (λ h → via u
          (λ x → fst (h x)) (λ x → cong (snd ∘ fst) (snd (h x))))
          (Dim.sphere (suc n) (λ x → fiber BM.toPullback ((tt , fst u x) , p x))
            (λ x → isConnectedFun≤ _ _ _ r BM.isConnected-toPullback ((tt , fst u x) , p x)))

    abstract
      free : (u : S₊∙ (suc n) →∙ C) (b : S₊ (suc (suc d))) →
        ((x : S₊ (suc n)) → collapse (fst u x) ≡ b) →
        pos k ℤ[ G ]· ST.∣ u ∣₂ ≡ 1π' (suc n)
      free u b p = Tr.rec (ST.squash₂ _ _) (λ q →
        factor u (λ x → raise (fst u x) (q ∙ sym (p x))))
        (fst (isConnectedPath 1 (isConnectedSubtr' (suc d) 2 (sphereConnected (suc (suc d))))
          (fst e (P.inl tt)) b))

      kernel : (x : fst G) → fst send x ≡ 1π' (suc n) →
        pos k ℤ[ G ]· x ≡ 1π' (suc n)
      kernel = ST.elim (λ _ → isProp→isSet (isPropΠ (λ _ → ST.squash₂ _ _))) λ u p →
        T.rec (ST.squash₂ _ _) (λ q → free u north (λ x → cong (λ v → fst v x) q))
          (Iso.fun (ST.PathIdTrunc₀Iso {a = project ∘∙ u} {b = const∙ _ _}) p)
