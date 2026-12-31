{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module CriticalHopfParity where

-- An integral invariant nonzero on the Whitehead square detects
-- the suspension kernel. When that value has absolute value two,
-- excluding one makes the double suspension surjective.
open import Cubical.Foundations.Prelude
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.Base using (Group₀)
open import Cubical.Data.Int using (abs)
import HopfInvariantSection as Sections
open import Cubical.Data.Int using (ℤ; pos; -_; abs→⊎)
open import Cubical.Data.Sum.Base using (_⊎_; inl; inr)
open import Cubical.Data.Fin.Base using (fzero; fone)
open import Cubical.Data.Nat using (snotz)
open import Cubical.Relation.Nullary using (¬_)
import Cubical.Data.Empty as Empty
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
open import Cubical.Algebra.Group.Instances.Int using (ℤGroup)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_; ℤ/2-elim)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; ℤ·≡·; rUnitℤ·)
open import StemThree.CyclicCoordinateBound using (modulo; modulo-zero-multiple)

module RankOneKernel where
  -- Two integer coordinates on a group have the same kernel if one
  -- factors through the other and takes a nonzero value.
  open import Cubical.Data.Int using (ℤ; pos; ·rCancel; ·Comm)
  open import Cubical.Relation.Nullary using (¬_)
  open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
  open import Cubical.Algebra.Group.Properties using (module GroupTheory)
  open import Cubical.Algebra.Group.Instances.Int using (ℤGroup)
  open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; ℤ·≡·; rUnitℤ·)

  module On (A : Group₀) (p h : GroupHom A ℤGroup)
    (kernel : (x : fst A) → isInKer p x → isInKer h x)
    (w : fst A) (nz : ¬ isInKer h w) where

    private
      module G = GroupStr (snd A)
      module Z = GroupStr (snd ℤGroup)
      open IsGroupHom

      same : (u v : fst A) → fst p u ≡ fst p v → fst h u ≡ fst h v
      same u v e = GroupTheory.·CancelR ℤGroup (Z.inv (fst h v))
        (sym (pres· (snd h) u _ ∙ cong (fst h u Z.·_) (presinv (snd h) v))
          ∙ kernel (u G.· G.inv v)
            (pres· (snd p) u _ ∙ cong₂ Z._·_ e (presinv (snd p) v) ∙ Z.·InvR _)
          ∙ sym (Z.·InvR _))

    abstract
      reflect : (x : fst A) → isInKer h x → isInKer p x
      reflect x z = ·rCancel (fst h w) (fst p x) (pos 0)
        (ℤ·≡· (fst p x) (fst h w) ∙ sym (homPresℤ· h w (fst p x))
          ∙ same (fst p x ℤ[ A ]· w) (fst p w ℤ[ A ]· x)
            (homPresℤ· p w (fst p x) ∙ sym (ℤ·≡· (fst p x) (fst p w))
             ∙ ·Comm (fst p x) (fst p w) ∙ ℤ·≡· (fst p w) (fst p x)
             ∙ sym (homPresℤ· p x (fst p w)))
          ∙ homPresℤ· h x (fst p w) ∙ cong (fst p w ℤ[ ℤGroup ]·_) z
          ∙ rUnitℤ· ℤGroup (fst p w) ∙ sym (ℤ·≡· (pos 0) (fst h w)))
        nz

module At {D A B : Group₀}
  (first : GroupHom D A) (E : GroupHom A B) (H : GroupHom A ℤGroup)
  (x : fst A) (absolute : abs (fst H x) ≡ 2)
  (first-invariant : (a : fst D) → isInKer H (fst first a))
  (coord : GroupHom A ℤGroup)
  (exact : (a : fst A) → isInKer coord a → isInIm first a)
  (cover : isSurjective E)
  (multiple : (a : fst A) → T.∥ Σ[ u ∈ ℤ ] u ℤ[ A ]· x ≡ a ∥₁ → isInKer E a)
  (kernel : (a : fst A) → isInKer E a → T.∥ Σ[ u ∈ ℤ ] u ℤ[ A ]· x ≡ a ∥₁) where

  private
    open import Cubical.Data.Int using (isSetℤ)
    exact-zero : (a : fst A) → isInKer coord a → isInKer H a
    exact-zero a z = T.rec (isSetℤ _ _) (λ { (b , r) →
      cong (fst H) (sym r) ∙ first-invariant b }) (exact a z)
    module Test = RankOneKernel.On A coord H exact-zero x (λ z → snotz (sym absolute ∙ cong abs z))

  abstract
    lift-zero : (a : fst A) → isInKer H a → isInIm first a
    lift-zero a z = exact a (Test.reflect a z)

  NoOne = (a : fst A) → ¬ fst H a ≡ pos 1
  modH = compGroupHom H (modulo 1)
  Even = (a : fst A) → isInKer modH a

  private
    module U = GroupStr (snd A)
    module Z = GroupStr (snd ℤGroup)
    module F = GroupStr (snd (ℤGroup/ 2))
    open IsGroupHom

    open import Cubical.Algebra.Group.MorphismProperties using (makeIsGroupHom)
    open import Cubical.Algebra.Group.ZAction using (distrℤ·)
    column : GroupHom ℤGroup A
    column = (_ℤ[ A ]· x) , makeIsGroupHom (distrℤ· A x)

    abstract
      oriented : Σ[ u ∈ ℤ ] fst H (fst column u) ≡ pos 2
      oriented = choose (abs→⊎ _ 2 absolute)
        where
        choose : (fst H x ≡ pos 2) ⊎ (fst H x ≡ - pos 2) →
          Σ[ u ∈ ℤ ] fst H (fst column u) ≡ pos 2
        choose (inl p) = pos 1 , cong (fst H) (U.·IdR x) ∙ p
        choose (inr p) = - pos 1 , presinv (snd (compGroupHom column H)) (pos 1) ∙ cong -_ (cong (fst H) (U.·IdR x) ∙ p)

      fit : (z : ℤ) → isInKer (modulo 1) z →
        Σ[ u ∈ ℤ ] fst H (fst column u) ≡ z
      fit z p = let t = modulo-zero-multiple 1 z p in
        (fst t ℤ[ ℤGroup ]· fst oriented) , homPresℤ· (compGroupHom column H) (fst oriented) (fst t)
        ∙ cong (fst t ℤ[ ℤGroup ]·_) (snd oriented) ∙ sym (ℤ·≡· (fst t) (pos 2)) ∙ snd t

      impossible : NoOne → (a : fst A) → fst modH a ≡ fone → Empty.⊥
      impossible none a p = none (U.inv (fst column (fst z)) U.· a)
        (pres· (snd H) _ a ∙ cong (Z._· fst H a)
          (presinv (snd H) _ ∙ cong Z.inv (snd z)) ∙ cong (Z.inv d Z.·_)
            (sym (sym (Z.·Assoc (fst H a) (Z.inv (pos 1)) (pos 1))
            ∙ cong (fst H a Z.·_) (Z.·InvL (pos 1)) ∙ Z.·IdR _))
          ∙ Z.·Assoc (Z.inv d) d (pos 1) ∙ cong (Z._· pos 1) (Z.·InvL d) ∙ Z.·IdL (pos 1))
        where
        d : ℤ
        d = fst H a Z.· Z.inv (pos 1)
        z : Σ[ u ∈ ℤ ] fst H (fst column u) ≡ d
        z = fit d (pres· (snd (modulo 1)) _ _ ∙ cong₂ F._·_ p (presinv (snd (modulo 1)) (pos 1)) ∙ F.·InvR fone)

  abstract
    even : NoOne → Even
    even n a = ℤ/2-elim {A = λ i → fst modH a ≡ i → fst modH a ≡ fzero}
      (λ p → p) (λ p → Empty.rec (impossible n a p)) (fst modH a) refl

    onto : NoOne → isSurjective (compGroupHom first E)
    onto no y = T.rec T.squash₁ (λ { (a , q) → T.map
      (λ { (b , p) → b , cong (fst E) p ∙ pres· (snd E) _ a
        ∙ cong (Z'._· fst E a) (presinv (snd E) _ ∙ cong Z'.inv (multiple _
          T.∣ fst (z a) , refl ∣₁) ∙ sym (Z'.·IdL _) ∙ Z'.·InvR _) ∙ Z'.·IdL _ ∙ q })
      (lift-zero (U.inv (v a) U.· a) (pres· (snd H) _ a ∙ cong (Z._· fst H a)
        (presinv (snd H) (v a) ∙ cong Z.inv (snd (z a))) ∙ Z.·InvL _)) }) (cover y)
      where
      module Z' = GroupStr (snd B)
      z : (a : fst A) → Σ[ u ∈ ℤ ] fst H (fst column u) ≡ fst H a
      z a = fit (fst H a) (even no a)
      v : fst A → fst A
      v a = fst column (fst (z a))

  module Detect = Sections.Detect H E x (λ z → snotz (sym absolute ∙ cong abs z)) kernel

  -- The kernel of the second suspension consists of multiples of
  -- the Whitehead square. No nonzero one is a first suspension.
  abstract
    cancel : (x : fst D) → isInKer (compGroupHom first E) x → isInKer first x
    cancel x q = Detect.distinguishes _ _ (first-invariant x) (IsGroupHom.pres1 (snd H))
      (q ∙ sym (IsGroupHom.pres1 (snd E)))
