{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StemSeven.PeriodCarry where

-- Blakers–Massey lifts a null projection to an actual map into
-- the lower stage. Multiply exponents of the lower stage and
-- the quotient to obtain an exponent of the middle stage.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (fiber; _≃_; invEq; retEq)
open import Cubical.Foundations.Univalence using (ua)
open import Cubical.Foundations.GroupoidLaws using (lUnit)
open import Cubical.Foundations.HLevels using (isPropΠ)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Nat using (ℕ; suc; _·_)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Sigma using (ΣPathP; _×_)
open import Cubical.Data.Unit using (tt; Unit)
open import Cubical.HITs.Sn using (S₊; S₊∙; ptSn)
import Cubical.HITs.Pushout as P
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.Truncation as Tr
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.BlakersMassey using (module BlakersMassey□)
open import Cubical.Homotopy.Group.Base
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import StemThree.TwoPrimaryReadout using (multiply)
open import StemSeven.CircleExponents using (Exponent)
import SyntheticGeometry.Cellular.HomotopyDimension as Dim

Everywhere : ℕ → Type₀ → Type₀
Everywhere k A = (a : A) → Exponent k (π'Gr 8 (A , a))

abstract
  transport-period : (k : ℕ) {A B : Type₀} → A ≃ B → isConnected 2 B →
    (b : B) → Exponent k (π'Gr 8 (B , b)) → Everywhere k A
  transport-period k {A} {B} e cb b p = subst (Everywhere k) (sym (ua e))
    (λ b' x → Tr.rec (ST.squash₂ _ _)
      (λ q → subst (λ z → Exponent k (π'Gr 8 (B , z))) q p x)
      (fst (isConnectedPath 1 cb b b')))

module On {A B : Type₀} (i : A → B)
  (ca : isConnected 6 A) (ci : isConnectedFun 7 i) where
  private
    module BM = BlakersMassey□ (λ (_ : A) → tt) i 5 6
      (isConnected→isConnectedFun _ ca) ci

  abstract
    factor : (y : S₊ 9 → B) → (b : P.cofib i) →
      ((x : S₊ 9) → P.inr (y x) ≡ b) →
      T.∥ Σ[ z ∈ (S₊ 9 → A) ] ((x : S₊ 9) → i (z x) ≡ y x) ∥₁
    factor y b g = Tr.rec T.squash₁ (λ q →
      let w : S₊ 9 → Σ (Unit × B) BM.PushoutPath×
          w = λ x → (tt , y x) , q ∙ sym (g x) in
      T.map (λ h → (λ x → fst (h x)) , λ x → cong (snd ∘ fst) (snd (h x)))
        (Dim.sphere 9 (λ x → fiber BM.toPullback (w x))
          (λ x → isConnectedFunSubtr 10 1 _ BM.isConnected-toPullback (w x))))
      (fst (isConnectedPath 1 (isConnectedSubtr 2 6 (isConnectedCofib 6 ci)) (P.inl tt) b))

  module At (b : B) (d : ℕ) (low : Everywhere d A) where
    X : Pointed₀
    X = B , b
    G = π'Gr 8 X
    private
      abstract
        via : (u : S₊∙ 9 →∙ X) → (z : S₊ 9 → A) →
          ((x : S₊ 9) → i (z x) ≡ fst u x) →
          pos d ℤ[ G ]· ST.∣ u ∣₂ ≡ 1π' 9
        via u z h = let a = z (ptSn 9)
                        v = h (ptSn 9)
                        g : (A , a) →∙ X
                        g = i , v ∙ snd u
                        t = π'∘∙Hom 8 g
                        q : g ∘∙ (z , refl) ≡ u
                        q = ΣPathP (funExt h , (sym (lUnit (v ∙ snd u)) ◁ λ j → compPath-filler' v (snd u) (~ j)))
                    in cong (pos d ℤ[ G ]·_) (sym (cong ST.∣_∣₂ q))
                      ∙ sym (homPresℤ· t ST.∣ (z , refl) ∣₂ (pos d))
                      ∙ cong (fst t) (low a ST.∣ (z , refl) ∣₂) ∙ IsGroupHom.pres1 (snd t)

        kernel : (h : X →∙ P.cofib∙ i) → fst h ≡ P.inr →
          (x : fst G) → fst (π'∘∙Hom 8 h) x ≡ 1π' 9 → pos d ℤ[ G ]· x ≡ 1π' 9
        kernel h e = ST.elim (λ _ → isProp→isSet (isPropΠ (λ _ → ST.squash₂ _ _))) λ u p →
          T.rec (ST.squash₂ _ _) (λ q → T.rec (ST.squash₂ _ _) (λ { (z , t) → via u z t })
            (factor (fst u) (P.inl tt) (λ x → sym (funExt⁻ e (fst u x)) ∙ cong (λ v → fst v x) q)))
          (Iso.fun (ST.PathIdTrunc₀Iso {a = h ∘∙ u} {b = const∙ _ _}) p)

    abstract
      carry : (k : ℕ) → Exponent k (π'Gr 8 (P.cofib∙ i)) → Exponent (d · k) G
      carry k high x = multiply G x d k ∙ Tr.rec (ST.squash₂ _ _)
        (λ p → let h : X →∙ P.cofib∙ i
                   h = P.inr , p
               in kernel h refl _ (homPresℤ· (π'∘∙Hom 8 h) x (pos k) ∙ high _))
        (fst (isConnectedPath 1 (isConnectedSubtr 2 6 (isConnectedCofib 6 ci)) (P.inr b) (P.inl tt)))
