{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module MooreMapping where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Function using (_∘_; idfun)
open import Cubical.Foundations.Equiv using (fiber; invEq; retEq; secEq)
open import Cubical.Foundations.Isomorphism using (Iso; isoToEquiv; invIso)
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.GroupoidLaws using (cong-∙; lCancel; lUnit; rUnit; rCancel; assoc)
open import Cubical.Data.Unit using (tt; Unit)
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.Data.Int.Base using (pos; abs; ℤ)
open import Cubical.HITs.Sn using (S₊; S₊∙; ptSn; sphereConnected)
open import Cubical.HITs.Susp using (Susp; Susp∙; north; south; merid; suspFun)
import Cubical.HITs.Pushout as P
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.Truncation as Tr
open import Cubical.Homotopy.Loopspace using (Ω; Ω→; Ω→pres∙; ΩfunExtIso)
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.Group.Base using (π'; 1π'; π'Gr; π'∘∙Hom; IsoΩSphereMap)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInIm; isInKer)
open import CellObstruction using (Null; free; pointed; attach)
import LoopSquare
open ST using (∣_∣₂)

-- Any map from the binary Moore space into a loop space dies after
-- two squarings. No exponent assumption on the homotopy groups of the target.
open import Cubical.HITs.Sn.Degree using (degree; degreeSusp)
open import Cubical.Homotopy.Group.PinSn using (πₙ'Sⁿ-gen-by-idfun; πₙ'Sⁿ≅ℤ-idfun∙)
open import CellObstruction using (module Arithmetic)
import SphereWeight
import JoinDegree
import FreeScalar
import BoundaryLift
open import Cubical.HITs.Sn.Degree using (πₙSⁿCompComm)

private
  twice : (n : ℕ) (g : S₊ (suc n) → S₊ (suc n)) → abs (degree (suc n) g) ≡ 2 →
    (p : g (ptSn (suc n)) ≡ ptSn (suc n)) →
    (B : Pointed₀) → isConnected 2 (typ (Ω B)) → (h : S₊ (suc n) → typ (Ω B)) →
    Null (h ∘ g) → Null (λ z → h z ∙ h z)
  twice n g e p B c h a = T.rec T.squash₁ (λ u → test (h , u) a) base
    where
    base : T.∥ h (ptSn (suc n)) ≡ refl ∥₁
    base = Tr.rec T.squash₁ T.∣_∣₁ (fst (isConnectedPath 1 c _ _))
    module L = LoopSquare.On B
    module S = SphereWeight.At n
    G = π'Gr n L.L
    d : S.S →∙ S.S
    d = g , p
    k = πₙ'Sⁿ-gen-by-idfun n ∣ d ∣₂
    weight : abs (fst k) ≡ 2
    weight = cong abs (sym (JoinDegree.pointed n d ∙ S.coordinate S.coord
      (πₙ'Sⁿ≅ℤ-idfun∙ n) ∣ d ∣₂ (fst k) (snd k))) ∙ e
    test : (f : S.S →∙ L.L) → Null (fst f ∘ g) → Null (fst L.square ∘ fst f)
    test f q = free (L.square ∘∙ f) (L.doubles n ∣ f ∣₂
      ∙ cong (λ j → pos j ℤ[ G ]· ∣ f ∣₂) (sym weight)
      ∙ Arithmetic.positive G ∣ f ∣₂ (fst k)
        (cong (fst k ℤ[ G ]·_) (sym (cong ∣_∣₂ (∘∙-idˡ f)))
        ∙ sym (homPresℤ· (π'∘∙Hom n f) S.gen (fst k))
        ∙ cong (fst (π'∘∙Hom n f)) (sym (snd k)) ∙ pointed (f ∘∙ d) q))

module At (g : S₊ 13 → S₊ 13) (e : abs (degree 13 g) ≡ 2)
  (B : Pointed₀) (c : isConnected 2 (typ (Ω B))) where
  module L = LoopSquare.On B
  s = fst L.square
  M = P.cofib g
  i : S₊ 13 → M
  i = P.inr
  q : M → S₊ 14
  q (P.inl _) = north
  q (P.inr _) = south
  q (P.push x j) = merid x j

  private
    factor : (f : M → typ L.L) → (z : typ L.L) → (f ∘ i) ≡ (λ _ → z) →
      Σ[ t ∈ (S₊ 14 → typ L.L) ] (t ∘ q ≡ f)
    factor f z p = t , funExt eq
      where
      a : (x : S₊ 13) → f (P.inl tt) ≡ f (i (g x))
      a x = cong f (P.push x)
      t : S₊ 14 → typ L.L
      t north = f (P.inl tt)
      t south = z
      t (merid x j) = (a x ∙ funExt⁻ p (g x)) j
      eq : (x : M) → t (q x) ≡ f x
      eq (P.inl _) = refl
      eq (P.inr y) = sym (funExt⁻ p y)
      eq (P.push x j) k = compPath-filler (a x) (funExt⁻ p (g x)) (~ k) j

    null-top : (t : S₊ 14 → typ L.L) → Null (s ∘ t ∘ q)
    null-top t = Tr.rec T.squash₁ (λ p → read (t , p)) (fst (isConnectedPath 1 c _ _))
      where
      blank : (u : M) → suspFun g (q u) ≡ north
      blank (P.inl _) = refl
      blank (P.inr x) = sym (merid x)
      blank (P.push x j) k = merid (g x) (j ∧ ~ k)
      a = FreeScalar.pinch 13 2
      dies : Null (a ∘ q)
      dies = T.rec T.squash₁ (λ { (v , t) → T.map (λ r → v north ,
        cong (_∘ q) (sym t ∙ r) ∙ funExt λ x → cong v (blank x))
          (πₙSⁿCompComm 13 (suspFun g) v) })
        (FreeScalar.adjust 13 2 (suspFun g) a (cong abs (sym (degreeSusp 13 g)) ∙ e)
          (FreeScalar.value 13 2))
      read : (u : S₊∙ 14 →∙ L.L) → Null (s ∘ fst u ∘ q)
      read u = T.rec T.squash₁ (λ r → T.map (λ { (z , p) → fst u z ,
        cong (λ j → fst j ∘ q) r ∙ cong (fst u ∘_) p }) dies)
        (Iso.fun (ST.PathIdTrunc₀Iso {a = L.square ∘∙ u} {b = u ∘∙ b}) eq)
        where
        b = BoundaryLift.pinchMultiple 2 (idfun∙ (S₊∙ 14))
        eq : ∣ L.square ∘∙ u ∣₂ ≡ ∣ u ∘∙ b ∣₂
        eq = L.doubles 13 ∣ u ∣₂
          ∙ cong (pos 2 ℤ[ π'Gr 13 L.L ]·_) (sym (cong ∣_∣₂ (∘∙-idˡ u)))
          ∙ sym (homPresℤ· (π'∘∙Hom 13 u) ∣ idfun∙ (S₊∙ 14) ∣₂ (pos 2))
          ∙ cong (fst (π'∘∙Hom 13 u)) (BoundaryLift.pinchMultiple-class 13 2 (idfun∙ (S₊∙ 14)))

  abstract
    kill : (f : M → typ L.L) → Null (s ∘ s ∘ f)
    kill f = T.rec T.squash₁ (λ { (z , p) →
      let (t , r) = factor (s ∘ f) z p
      in subst Null (cong (s ∘_) r) (null-top t) })
      (Tr.rec T.squash₁ (λ p → twice 12 g e p B c (f ∘ i)
        T.∣ f (P.inl tt) , funExt (λ x → sym (cong f (P.push x))) ∣₁)
        (fst (isConnectedPath 1 (isConnectedSubtr 2 12 (sphereConnected 13)) _ _)))
