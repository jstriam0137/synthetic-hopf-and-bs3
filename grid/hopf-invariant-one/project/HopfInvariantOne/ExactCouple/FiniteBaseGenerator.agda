{-# OPTIONS --safe --cubical #-}
module HopfInvariantOne.ExactCouple.FiniteBaseGenerator where

-- A genuine two-element source identifies a nonzero hit with the
-- differential of its distinguished generator.  The source equivalence
-- is with the library's actual additive group Z/2, not an assumed list
-- of alternatives for an otherwise unspecified source group.
-- No identification of this generator with an Ext class h_4 is made here.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Data.Sigma
open import Cubical.Data.Sum using (_⊎_; inl; inr)
open import Cubical.Data.Fin using (fzero; fone; fzero≠fone)
open import Cubical.Data.Empty as Empty using (⊥)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤ/2-elim)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
import Cubical.HITs.PropositionalTruncation as PT
open import HopfInvariantOne.ExactCouple.FiniteWindow
import HopfInvariantOne.ExactCouple.FiniteBase as FB

private
  variable
    ℓ ℓ' : Level

module F2Line {A : AbGroup ℓ} (line : AbGroupEquiv ℤ/2 A) where

  private
    module Ag = AbGroupStr (A .snd)
    module e = IsGroupHom (line .snd)

  generator : A .fst
  generator = line .fst .fst fone

  -- The alternatives are proved by the eliminator for the actual Z/2
  -- carrier and the inverse laws of the supplied group equivalence.
  coordinate-cases : (b : ℤ/2 .fst)
    → (line .fst .fst b ≡ Ag.0g) ⊎ (line .fst .fst b ≡ generator)
  coordinate-cases = ℤ/2-elim (inl e.pres1) (inr refl)

  source-cases : (x : A .fst) → (x ≡ Ag.0g) ⊎ (x ≡ generator)
  source-cases x with coordinate-cases (invEq (line .fst) x)
  ... | inl p = inl (sym (secEq (line .fst) x) ∙ p)
  ... | inr p = inr (sym (secEq (line .fst) x) ∙ p)

  generator-nonzero : generator ≡ Ag.0g → ⊥
  generator-nonzero p = fzero≠fone
    (sym (retEq (line .fst) fzero)
      ∙ cong (invEq (line .fst)) (e.pres1 ∙ sym p)
      ∙ retEq (line .fst) fone)

  -- A merely existing preimage is sufficient.  The only elimination from
  -- propositional truncation has a target equality in an abelian group set.
  generator-detects-nonzero-image : {B : AbGroup ℓ'}
    (d : AbGroupHom A B) (y : B .fst)
    → (y ≡ AbGroupStr.0g (B .snd) → ⊥)
    → PT.∥ Σ[ x ∈ A .fst ] (d .fst x ≡ y) ∥₁
    → d .fst generator ≡ y
  generator-detects-nonzero-image {B = B} d y nonzero =
    PT.rec (AbGroupStr.is-set (B .snd) _ _) from-preimage
    where
    from-case : (x : A .fst) → d .fst x ≡ y
      → (x ≡ Ag.0g) ⊎ (x ≡ generator) → d .fst generator ≡ y
    from-case x dx (inl x-zero) = Empty.rec (nonzero
      (sym dx ∙ cong (d .fst) x-zero ∙ IsGroupHom.pres1 (d .snd)))
    from-case x dx (inr x-generator) = sym (cong (d .fst) x-generator) ∙ dx

    from-preimage : Σ[ x ∈ A .fst ] (d .fst x ≡ y)
      → d .fst generator ≡ y
    from-preimage (x , dx) = from-case x dx (source-cases x)

module FiniteBaseClosure (window : SecondaryWindow ℓ)
  (lower : LowerDiagram window)
  (line : AbGroupEquiv ℤ/2 (Construction.SH.Homology window)) where

  module W = Construction window
  module Base = FiniteBaseCase window lower
  module Line = F2Line {A = W.SH.Homology} line
  open SecondaryWindow window using (C; step)
  open LowerDiagram lower using (D0; lower0; lower1)

  generator : W.SH.Homology .fst
  generator = Line.generator

  layer-class : C .fst → W.TH.Homology .fst
  layer-class c = W.TH.class (W.layer-cycle c)

  -- The geometric depth-three and zeroth-layer hypotheses enter through
  -- LowerDiagram and finite-base-d2-image.  The nonzero target then rules
  -- out the zero source class and identifies the actual generator value.
  finite-base-d2-generator : (c : C .fst)
    → lower0 .fst (lower1 .fst (step .fst c)) ≡ FB.zero-of D0
    → (layer-class c ≡ W.TH.Hg.0g → ⊥)
    → W.d2 generator ≡ layer-class c
  finite-base-d2-generator c killed nonzero =
    Line.generator-detects-nonzero-image {B = W.TH.Homology}
      W.d2Hom (layer-class c) nonzero
      (Base.finite-base-d2-image c killed)

  -- A later Ext comparison may name the distinguished source element.
  -- That identification remains an explicit equality, not a renaming of
  -- the source homology or an identification built into the theorem target.
  finite-base-d2-named-generator : (h : W.SH.Homology .fst)
    → generator ≡ h
    → (c : C .fst)
    → lower0 .fst (lower1 .fst (step .fst c)) ≡ FB.zero-of D0
    → (layer-class c ≡ W.TH.Hg.0g → ⊥)
    → W.d2 h ≡ layer-class c
  finite-base-d2-named-generator h name c killed nonzero =
    sym (cong W.d2 name) ∙ finite-base-d2-generator c killed nonzero
