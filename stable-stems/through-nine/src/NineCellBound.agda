{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module NineCellBound where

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
open import Cubical.Data.Nat using (ℕ; suc; _·_; _+_)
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

open import Cubical.Foundations.Equiv using (idEquiv; compEquiv; invEquiv)
open import Cubical.Foundations.Isomorphism using (isoToEquiv)
open import Cubical.HITs.Sn using (sphereConnected)
open import Cubical.HITs.Susp using (Susp; congSuspEquiv)
open import StemSeven.NineRunExcision using (up; c-up; cf-up; quotient; module BM; move-exp)
open import StemSeven.PairCollapse using (inc; pair)
open import StemSeven.EnhancedChain using (Enhanced)
import StemSeven.PairQuotient as Pairs
import StemSeven.MiddleDegree as Degrees
import NineCellPairs as Cells

Everywhere : ℕ → Type₀ → Type₀
Everywhere k A = (a : A) → Exponent k (π'Gr 12 (A , a))

module Carry {A B : Type₀} (i : A → B)
  (ca : isConnected 8 A) (ci : isConnectedFun 9 i) where
  private module M = BM 7 8 13 i ca ci (1 , refl)
  module At (b : B) (d : ℕ) (low : Everywhere d A) where
    X : Pointed₀
    X = B , b
    G = π'Gr 12 X
    private
      abstract
        via : (u : S₊∙ 13 →∙ X) → (z : S₊ 13 → A) →
          ((x : S₊ 13) → i (z x) ≡ fst u x) →
          pos d ℤ[ G ]· ST.∣ u ∣₂ ≡ 1π' 13
        via u z h = let a = z (ptSn 13)
                        v = h (ptSn 13)
                        g : (A , a) →∙ X
                        g = i , v ∙ snd u
                        t = π'∘∙Hom 12 g
                        q : g ∘∙ (z , refl) ≡ u
                        q = ΣPathP (funExt h , (sym (lUnit (v ∙ snd u)) ◁ λ j → compPath-filler' v (snd u) (~ j)))
                    in cong (pos d ℤ[ G ]·_) (sym (cong ST.∣_∣₂ q))
                      ∙ sym (homPresℤ· t ST.∣ (z , refl) ∣₂ (pos d))
                      ∙ cong (fst t) (low a ST.∣ (z , refl) ∣₂) ∙ IsGroupHom.pres1 (snd t)

        kernel : (h : X →∙ P.cofib∙ i) → fst h ≡ P.inr →
          (x : fst G) → fst (π'∘∙Hom 12 h) x ≡ 1π' 13 → pos d ℤ[ G ]· x ≡ 1π' 13
        kernel h e = ST.elim (λ _ → isProp→isSet (isPropΠ (λ _ → ST.squash₂ _ _))) λ u p →
          T.rec (ST.squash₂ _ _) (λ q → T.rec (ST.squash₂ _ _) (λ { (z , t) → via u z (funExt⁻ t) })
            (M.pull (fst u) (λ x → sym (funExt⁻ e (fst u x)) ∙ cong (λ v → fst v x) q)))
          (Iso.fun (ST.PathIdTrunc₀Iso {a = h ∘∙ u} {b = const∙ _ _}) p)

    abstract
      carry : (k : ℕ) → Exponent k (π'Gr 12 (P.cofib∙ i)) → Exponent (d · k) G
      carry k high x = multiply G x d k ∙ Tr.rec (ST.squash₂ _ _)
        (λ p → let h : X →∙ P.cofib∙ i
                   h = P.inr , p
               in kernel h refl _ (homPresℤ· (π'∘∙Hom 12 h) x (pos k) ∙ high _))
        (fst (isConnectedPath 1 (isConnectedSubtr 2 8 (isConnectedCofib 8 ci)) (P.inr b) (P.inl tt)))


private
  twice : Type₀ → Type₀
  twice A = Susp (Susp A)

  abstract
    shift : {A : Type₀} (n k : ℕ) (u : S₊ (suc n) → S₊ (suc n)) →
      A ≃ P.cofib u → Exponent k (π'Gr 12 (P.cofib∙ (up 2 u))) → Everywhere k (twice A)
    shift n k u e = move-exp 12 k (compEquiv (congSuspEquiv (congSuspEquiv e))
      (invEquiv (quotient 2 u (idEquiv _)))) (isConnectedCofib 0
        (isConnectedFunCancel' (up 2 u) (λ _ → tt) 1
          (isConnected→isConnectedFun 2 (isConnectedSubtr' (2 + n) 2 (sphereConnected (3 + n))))
          (isConnected→isConnectedFun 1 (isConnectedSubtr' (3 + n) 1 (sphereConnected (3 + n))))))
        (P.inl tt)

module On (e : Enhanced) where
  open Enhanced e
  open Pairs.Q a₄ a₅ a₆ a₇ a₈ a₉ public
  private
    module D = Degrees.On t r₆ e₆ r₈ e₈
    w = StemSeven.PairCollapse.collapse ∘ a₉

    conn : isConnected 6 (typ Y6)
    conn = isConnectedCofib 4 (isConnectedComp (inc a₅) (inc a₄) 5
      (inrConnected 5 (λ _ → tt) a₅ (isConnected→isConnectedFun 5 (isConnectedSubtr 5 1 (sphereConnected 5))))
      (inrConnected 5 (λ _ → tt) a₄ (isConnected→isConnectedFun 5 (sphereConnected 4))))

    conn' : isConnected 6 (typ Y8)
    conn' = isConnectedFun→isConnected 6 (isConnectedFunCancel i (λ _ → tt) 5
      (isConnectedFunSubtr 5 2 i ci) (isConnected→isConnectedFun 6 conn))

    module I = Carry (up 2 i) (c-up 2 6 conn) (cf-up 2 7 i ci)
    module J = Carry (up 2 j) (c-up 2 6 conn') (cf-up 2 7 j cj)

    middle : P.cofib i ≃ P.cofib v
    middle = compEquiv (isoToEquiv (P.PushoutDistr.PushoutDistrIso (λ _ → tt) q6 (inc a₇ ∘ inc a₆)))
      (pair a₆ a₇)

    top : P.cofib j ≃ P.cofib w
    top = compEquiv (isoToEquiv (P.PushoutDistr.PushoutDistrIso (λ _ → tt) q8 (inc a₉ ∘ inc a₈)))
      (pair a₈ a₉)

    abstract
      six : Everywhere 2 (twice (typ Y6))
      six = shift 4 2 u (pair a₄ a₅) (Cells.lower (up 2 u))

      four : Exponent 4 (π'Gr 12 (P.cofib∙ (up 2 i)))
      four x = T.rec (ST.squash₂ _ _) (λ { (p , d) →
        subst (Everywhere 4) (sym (ua (quotient 2 i (idEquiv _))))
          (shift 6 4 v middle (Cells.middle (v , p) d)) (P.inl tt) x }) D.degree₄

      eight : Everywhere 8 (twice (typ Y8))
      eight b = I.At.carry b 2 six 4 four

      final : Exponent 4 (π'Gr 12 (P.cofib∙ (up 2 j)))
      final = subst (Everywhere 4) (sym (ua (quotient 2 j (idEquiv _))))
        (shift 8 4 w top (Cells.upper (up 2 w))) (P.inl tt)

  abstract
    bound : Everywhere 32 (twice (typ Y10))
    bound b = J.At.carry b 8 eight 4 final
