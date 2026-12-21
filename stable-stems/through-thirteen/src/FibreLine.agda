{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module FibreLine where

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

-- A two-cell calculation for a 4-sphere with an 8-cell attached.
-- The two axes in the relative fibre account for the low variation.
-- Each remaining coordinate of a fourfold multiple is a multiple of
-- one fixed class. The generator is taken under propositional truncation.
open import Cubical.HITs.Sn.Degree using (degree)
import Cubical.HITs.Join as J
open import Cubical.Foundations.Path using (compPath→Square)
import FibreVariation as Variation
import TwoCellSections
import SingleAttachment
import JamesPair
open import StemThree.TwoPrimaryReadout using (multiply)

private
  module Restriction {F : Type₀} (w : typ JamesPair.W → F)
      {Z : Type₀} (c : isConnected 17 Z) (f : P.cofib w → Z) where
    i : F → P.cofib w
    i = P.inr
    private
      module Extend (z : Z) (p : f ∘ i ≡ (λ _ → z)) where
        u = f (P.inl tt)
        r : typ JamesPair.W → u ≡ z
        r x = cong f (P.push x) ∙ funExt⁻ p (w x)
        abstract
          done : Null f
          done = Tr.rec T.squash₁ (λ a → T.map
            (λ t → z , funExt (eq a t))
            (Variation.wedge (λ x → r x ≡ a) (λ x → isConnectedSubtr 11 4
              (isConnectedPath 15 (isConnectedPath 16 c _ _) _ _))))
            (fst (isConnectedPath 1 (isConnectedSubtr 2 15 c) u z))
            where
            eq : (a : u ≡ z) → ((x : typ JamesPair.W) → r x ≡ a) →
              (y : P.cofib w) → f y ≡ z
            eq a t (P.inl _) = a
            eq a t (P.inr x) = funExt⁻ p x
            eq a t (P.push x i) j = compPath→Square
              {p = cong f (P.push x)} {q = refl} {r = a} {s = funExt⁻ p (w x)}
              (t x ∙ rUnit a) i j

    abstract
      complete : Null (f ∘ i) → Null f
      complete = T.rec T.squash₁ (λ { (z , p) → Extend.done z p })

module At (a : J.join (S₊ 3) (S₊ 3) → S₊ 4)
    (b : a (J.inl (ptSn 3)) ≡ north) where
  module O = TwoCellSections.Over a b
  F = O.F O.o
  module With (w : typ JamesPair.W → F) (cw : isConnectedFun 13 w)
      (g : S₊ 13 → S₊ 13) (e₂ : abs (degree 13 g) ≡ 2)
      (m : P.cofib g → P.cofib w) (cm : isConnectedFun 16 m)
      (U : Pointed₀) (c : isConnected 19 (typ U)) (h : isOfHLevel 21 (typ U))
      (d : P.cofib∙ w →∙ Ω (Ω U)) where
    C = P.cofib∙ w
    B = Ω U
    module L = Variation.Low U c h
    module S = LoopSquare.On B
    D = π'Gr 16 (Ω B)
    read = π'∘∙Hom 16 d

    Line : fst D → Type₀
    Line y = (x : π' 17 C) → T.∥ Σ[ k ∈ ℤ ] pos 4 ℤ[ D ]· fst read x ≡ k ℤ[ D ]· y ∥₁

    private
      cb = isConnectedPath 18 c (pt U) (pt U)
      f : F → typ (Ω B)
      f x = fst d (P.inr x)
      module Base = O.Lower L.four (L.For.quiet w g e₂ m cm) f

      module Upper (s : (x : S₊ 4) → O.M (typ (Ω B)) (O.j x))
          (t : subst (O.M (typ (Ω B))) O.base (L.four ∘ f) ≡ s north) where
        module Top = O.Upper B w cw s

        module Based (p : Top.letter (ptSn 18) ≡ pt B) where
          module R = SingleAttachment.At B cb Top.letter p
          module H = Top.After R.k R.connected (Tr.isOfHLevelTrunc 20)
          q : typ C → R.k (pt B) ≡ R.k (pt B)
          q x = cong R.k (L.four (fst d x))
          abstract
            dies : Null q
            dies = Restriction.complete w (isConnectedPath 17 R.connected _ _) q
              (H.finish T.∣ Tr.∣ P.inl tt ∣ₕ , funExt (λ x → cong Tr.∣_∣ₕ (sym (P.push x))) ∣₁
                (L.four ∘ f) t)

            result : Line R.generator
            result = ST.elim (λ _ → isProp→isSet T.squash₁) λ u →
              T.map (λ { (n , l) → n , multiply D (fst read ∣ u ∣₂) 2 2
                ∙ cong (pos 2 ℤ[ D ]·_) (sym (S.doubles 16 (fst read ∣ u ∣₂)))
                ∙ sym (S.doubles 16 ∣ S.square ∘∙ (d ∘∙ u) ∣₂) ∙ l })
                (R.read (S.square ∘∙ (S.square ∘∙ (d ∘∙ u)))
                  (T.map (λ { (z , p) → z , cong (_∘ fst u) p }) dies))

        abstract
          line : T.∥ Σ[ y ∈ fst D ] Line y ∥₁
          line = Tr.rec T.squash₁ (λ p → T.∣ Based.R.generator p , Based.result p ∣₁)
            (fst (isConnectedPath 1 (isConnectedSubtr 2 16 cb) _ _))

    abstract
      cyclic : T.∥ Σ[ y ∈ fst D ] Line y ∥₁
      cyclic = T.rec T.squash₁ (λ { (s , t) → Upper.line s t }) Base.extend
