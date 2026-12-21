{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module TwelfthLoopDescent where

-- The first looped suspension unit admits descent to any 22-type
-- whose restriction along the adjoint of W₁₁ is null. The difference
-- from the integral extension is that the filling space is a groupoid
-- here. A chosen nullhomotopy gives an actual extension.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (fiber)
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Foundations.HLevels using (isOfHLevel; isOfHLevelPath')
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.Data.Unit using (Unit; tt)
open import Cubical.HITs.Sn using (S₊; S₊∙)
open import Cubical.HITs.Susp using (toSuspPointed)
open import Cubical.Homotopy.Loopspace using (Ω; Ω→; Ω→∘∙)
open import Cubical.Homotopy.Connected
open import LoopExtension public using (Source; adjoint)
open import LoopExtension using (module Geometry)
open Geometry using (module B; f; cover; connected; base-high; cover-connected; agree; projects)

-- Unlike a vanishing statement for all classes on the fibre, this
-- hypothesis concerns just the restriction of the given class.
module Descent {A B Z : Type₀} (r : ℕ) (f : A → B)
    (conn : isConnectedFun r f) (b₀ : B) (base : isConnected 4 B)
    (level : isOfHLevel (suc (suc (suc r))) Z) (u : A → Z) where
  private
    Fill : B → Type₀
    Fill b = fiber (λ (w : Unit → Z) (_ : fiber f b) → w tt) (u ∘ fst)
    unique : (b : B) → isOfHLevel 3 (Fill b)
    unique b = isOfHLevelPrecomposeConnected 3 r (λ _ → Z , level)
      (λ _ → tt) (isConnected→isConnectedFun _ (conn b)) (u ∘ fst)

  abstract
    descend : Σ[ z ∈ Z ] ((x : fiber f b₀) → u (fst x) ≡ z) →
      Σ[ v ∈ (B → Z) ] v ∘ f ≡ u
    descend (z , p) =
      let s = Iso.inv (elim.isIsoPrecompose (λ (_ : Unit) → b₀) 3
                (λ b → Fill b , unique b) (isConnectedPoint 3 base b₀))
                (λ _ → (λ _ → z) , funExt λ x → sym (p x))
      in (λ b → fst (s b) tt) , funExt λ a → funExt⁻ (snd (s (f a))) (a , refl)

Target = Ω (Ω (S₊∙ 12))
inclusion : Source →∙ Target
inclusion = Ω→ (toSuspPointed (S₊∙ 11))

private
  g = Ω→ B.read
  opaque
    high : isConnectedFun 24 (fst g)
    high = isConnectedFunSubtr 24 8 _ (isConnectedΩ^→ 32 1 B.read B.read-connected)

    triangle : (x : typ Source) → fst g (fst f x) ≡ fst inclusion x
    triangle x = cong (λ h → fst h x) (sym (Ω→∘∙ B.read B.bottom) ∙ cong Ω→ agree)

private
  module Along {A B C S : Type₀} (f : A → B) (g : B → C) (h : A → C)
    (b : B) (c : isConnected 4 B) (cf : isConnectedFun 21 f) (cg : isConnectedFun 24 g)
    (e : (x : A) → g (f x) ≡ h x)
    (p : S → fiber f b) (cp : isConnectedFun 23 p)
    (t : S → A) (q : (s : S) → fst (p s) ≡ t s) where
    abstract
      run : {Z : Type₀} → isOfHLevel 24 Z → (u : A → Z) →
        Σ[ z ∈ Z ] ((s : S) → u (t s) ≡ z) →
        Σ[ v ∈ (C → Z) ] v ∘ h ≡ u
      run {Z} level u (z , a) = Iso.inv i v , funExt λ x →
        cong (Iso.inv i v) (sym (e x)) ∙ funExt⁻ (Iso.sec i v) (f x) ∙ funExt⁻ (snd d) x
        where
        small : Σ[ z ∈ Z ] ((x : fiber f b) → u (fst x) ≡ z)
        small = z , Iso.inv (elim.isIsoPrecompose p 23
          (λ x → (u (fst x) ≡ z) , isOfHLevelPath' 23 level _ _) cp)
          (λ s → cong u (q s) ∙ a s)
        d : Σ[ v ∈ (B → Z) ] v ∘ f ≡ u
        d = Descent.descend 21 f cf b c level u small
        v : B → Z
        v = fst d
        i : Iso (C → Z) (B → Z)
        i = elim.isIsoPrecompose g 24 (λ _ → Z , level) cg

abstract
  extend-over : {Z : Type₀} → isOfHLevel 24 Z → (u : typ Source → Z) →
    Σ[ z ∈ Z ] ((s : S₊ 20) → u (fst adjoint s) ≡ z) →
    Σ[ v ∈ (typ Target → Z) ] v ∘ fst inclusion ≡ u
  extend-over = Along.run (fst f) (fst g) (fst inclusion) (pt (Ω B.stage)) base-high connected high
    triangle (fst cover) (isConnectedFunSubtr 23 7 _ cover-connected) (fst adjoint) projects
