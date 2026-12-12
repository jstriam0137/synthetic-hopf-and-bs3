{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StemSeven.ConeTest where

-- A sufficient geometric criterion, with every input made explicit.
-- This file does not construct a K-theory functor. Its application is
-- local to the cone, bottom sphere and loop space of the target.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
import Cubical.Foundations.GroupoidLaws
import Cubical.Algebra.Group.Properties
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Data.Int using (ℤ; pos; _+_; pos+)
open import Cubical.Data.Nat.Base using (ℕ; zero; suc)
open import Cubical.Data.Nat.Mod using (_mod_)
open import Cubical.Data.Nat.Properties using (isSetℕ)
open import Cubical.Data.Unit using (tt)
open import Cubical.HITs.Sn using (S₊; S₊∙)
import Cubical.HITs.Pushout as Push
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.HITs.SetTruncation using (∣_∣₂)
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Homotopy.Group.SuspensionMap using (suspMap)
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.Instances.Int using (ℤGroup)
open import Cubical.Algebra.Group.Morphisms using (GroupHom; IsGroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·ℤ)
open import StemThree.FiniteFamilyBound using (Bound)
open import StemSeven.Projection using (G; Projection)
open import StemSeven.Criteria using (Stem)
open import StemSeven.Eigenvalue using (module Matrix; denominator; Unit240)
import StemSeven.Divisibility as Div
import CofiberLoopPower as Loop

record Operations : Type₁ where
  field
    K : Type₀ → Group₀
    pull : {X Y : Type₀} → (X → Y) → GroupHom (K Y) (K X)
    compose : {X Y Z : Type₀} (f : X → Y) (g : Y → Z) (v : fst (K Z))
      → fst (pull f) (fst (pull g) v) ≡ fst (pull (g ∘ f)) v
    ψ : (X : Type₀) → GroupHom (K X) (K X)
    natural : {X Y : Type₀} (f : X → Y) (v : fst (K Y))
      → fst (ψ X) (fst (pull f) v) ≡ fst (pull f) (fst (ψ Y) v)

module On (h : Projection) (ops : Operations) where
  open Operations ops
  module Test = Loop.On 14 (S₊∙ 8) h
  C = Push.cofib (fst h)
  Y = typ (Ω (S₊∙ 9))
  B = K C
  module V = GroupStr (snd B)
  module Z = GroupStr (snd ℤGroup)
  i : S₊ 8 → C
  i = Push.inr
  open IsGroupHom

  record Class : Type₀ where
    field
      u : fst (K Y)
      degree : GroupHom (K (S₊ 8)) ℤGroup
      eigen : fst (ψ Y) u ≡ pos 16 ℤ[ K Y ]· u
    measure : (S₊ 8 → Y) → ℤ
    measure f = fst degree (fst (pull f) u)
    field
      unit : measure (fst Test.σ) ≡ pos 1
      additive : (f g : S₊ 8 → Y) →
        measure (λ x → f x ∙ g x) ≡ measure f + measure g

  module Calculate (cls : Class) where
    open Class cls
    restriction = compGroupHom (pull i) degree
    bottom = fst restriction

    record Cells : Type₀ where
      field
        a b : fst B
        top : GroupHom B ℤGroup
        low : bottom a ≡ pos 1
        high : bottom b ≡ pos 0
        exact : (v : fst B) → bottom v ≡ pos 0 → T.∥ Σ[ d ∈ ℤ ] d ℤ[ B ]· b ≡ v ∥₁
        ta : fst top a ≡ pos 0
        tb : fst top b ≡ pos 1
        c : ℤ
        pa : fst (ψ C) a ≡ (pos 16 ℤ[ B ]· a) V.· (c ℤ[ B ]· b)
        pb : fst (ψ C) b ≡ pos 256 ℤ[ B ]· b

    abstract
      degree-power : (m : ℕ) → measure (fst (Test.power m)) ≡ pos m
      degree-power zero = cancel
        where
        trivial : S₊ 8 → Y
        trivial _ = refl
        value : ℤ
        value = measure trivial
        dup : value ≡ value + value
        dup = cong measure (funExt (λ _ → Cubical.Foundations.GroupoidLaws.rUnit refl))
          ∙ additive trivial trivial
        cancel : value ≡ pos 0
        cancel = Cubical.Algebra.Group.Properties.GroupTheory.·CancelL ℤGroup value
          (sym dup ∙ sym (Z.·IdR value))
      degree-power (suc n) = additive (fst Test.σ) (fst (Test.power n))
        ∙ cong₂ _+_ unit (degree-power n) ∙ sym (pos+ 1 n)

    module WithCells (cells : Cells) (good : Unit240 (Cells.c cells)) where
      open Cells cells
      private
        module M = Matrix B top (ψ C) a b c ta tb pa pb

        abstract
          coordinates : (y : fst B) (m : ℤ) → bottom y ≡ m
            → T.∥ Σ[ d ∈ ℤ ] M.elem m d ≡ y ∥₁
          coordinates y m p = T.map (λ { (d , e) → d ,
            cong (v V.·_) e ∙ V.·Assoc v (V.inv v) y
            ∙ cong (V._· y) (V.·InvR v) ∙ V.·IdL y }) (exact (V.inv v V.· y) null)
            where
            v : fst B
            v = m ℤ[ B ]· a
            null : bottom (V.inv v V.· y) ≡ pos 0
            null = pres· (snd restriction) _ _
              ∙ cong₂ Z._·_ (presinv (snd restriction) v ∙ cong Z.inv
                 (homPresℤ· restriction a m ∙ cong (m ℤ[ ℤGroup ]·_) low ∙ rUnitℤ·ℤ m)) p
              ∙ Z.·InvL m

          obstruction : (m : ℕ) → Test.Extension m → m mod 240 ≡ 0
          obstruction m (r , line) = T.rec (isSetℕ _ _)
            (λ { (d , e) → denominator c good m d (M.equation (pos m) d
              (cong (fst (ψ C)) e ∙ operation ∙ cong (pos 16 ℤ[ B ]·_) (sym e))) })
            (coordinates y (pos m) degree-r)
            where
            y : fst B
            y = fst (pull r) u
            operation : fst (ψ C) y ≡ pos 16 ℤ[ B ]· y
            operation = natural r u ∙ cong (fst (pull r)) eigen ∙ homPresℤ· (pull r) u (pos 16)
            degree-r : bottom y ≡ pos m
            degree-r = cong (fst degree) (compose i r u)
              ∙ cong measure (funExt line) ∙ degree-power m

      abstract
        detects : (m : ℕ) → Test.Null m → m mod 240 ≡ 0
        detects m p = T.rec (isSetℕ _ _) (obstruction m) (Test.null→extension m p)

      module Finish (bd : Bound 240 (fst G)) where
        private module Result = Div.On.From G ∣ suspMap 14 h ∣₂ detects bd
        equivalence : Stem
        equivalence = Result.equivalence
        at-one : fst (fst equivalence) (1 , tt) ≡ ∣ suspMap 14 h ∣₂
        at-one = Result.at-one
