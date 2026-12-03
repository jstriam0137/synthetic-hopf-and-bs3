{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Algebra.DirectSumSubsetBasis where

-- A decidable selected subgroup of an actual direct sum has exactly
-- the direct-sum basis indexed by the selected indices. The forward
-- map is literal inclusion of each basis element; its inverse discards
-- the unselected indices. This applies to arbitrary coefficient groups.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism using (iso; isoToEquiv)
open import Cubical.Data.Bool.Base using (Bool; true; false)
open import Cubical.Data.Bool.Properties using (false≢true; isSetBool)
open import Cubical.Data.Sigma using (Σ≡Prop)
import Cubical.Data.Empty as Empty
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.Group.Subgroup using (kerGroup≡)
import Cubical.Algebra.DirectSum.DirectSumHIT.UniversalProperty as UP
import HopfInvariantOne.Algebra.DirectSumSelection as Selection

module Construction (I : Type₀) (G : AbGroup ℓ-zero) (keep : I → Bool) where
  module All = Selection.Construction I (λ _ → G)
  module Selected = All.Subset keep

  Index : Type₀
  Index = Σ[ i ∈ I ] keep i ≡ true

  module Basis = Selection.Construction Index (λ _ → G)

  inclusion : AbGroupHom Basis.Total All.Total
  inclusion = UP.⊕HIT→H-hom Index Basis.Carrier Basis.structure All.Total
    (λ i → All.basis (i .fst))

  private
    choose : (i : I) (b : Bool) → keep i ≡ b → AbGroupHom G Basis.Total
    choose i false p = trivGroupHom
    choose i true p = Basis.basis (i , p)

  extract : AbGroupHom All.Total Basis.Total
  extract = UP.⊕HIT→H-hom I All.Carrier All.structure Basis.Total
    (λ i → choose i (keep i) refl)

  extract-included : (i : I) (selected : keep i ≡ true) (a : G .fst)
    → extract .fst (All.basis i .fst a) ≡ Basis.basis (i , selected) .fst a
  extract-included i selected a = cases (keep i) refl
    where
    cases : (b : Bool) (same : keep i ≡ b)
      → choose i b same .fst a ≡ Basis.basis (i , selected) .fst a
    cases false same = Empty.rec (false≢true (sym same ∙ selected))
    cases true same = cong (λ j → Basis.basis j .fst a)
      (Σ≡Prop (λ _ → isSetBool _ _) refl)

  extract-inclusion : (x : Basis.Total .fst) → extract .fst (inclusion .fst x) ≡ x
  extract-inclusion = Basis.hom-agreement Basis.Total (compGroupHom inclusion extract) idGroupHom
    (λ i a → extract-included (i .fst) (i .snd) a)

  inclusion-extract : (x : All.Total .fst) → inclusion .fst (extract .fst x) ≡ All.select keep .fst x
  inclusion-extract = All.hom-agreement All.Total (compGroupHom extract inclusion) (All.select keep) on-basis
    where
    on-basis : (i : I) (a : G .fst)
      → inclusion .fst (extract .fst (All.basis i .fst a)) ≡ All.select keep .fst (All.basis i .fst a)
    on-basis i a = cases (keep i) refl
      where
      cases : (b : Bool) (same : keep i ≡ b)
        → inclusion .fst (choose i b same .fst a) ≡ All.select keep .fst (All.basis i .fst a)
      cases false same = IsGroupHom.pres1 (inclusion .snd) ∙ sym (All.select-excluded keep i a same)
      cases true same = sym (All.select-included keep i a same)

  select-inclusion : (x : Basis.Total .fst)
    → All.select keep .fst (inclusion .fst x) ≡ inclusion .fst x
  select-inclusion = Basis.hom-agreement All.Total (compGroupHom inclusion (All.select keep)) inclusion
    (λ i a → All.select-included keep (i .fst) a (i .snd))

  toSubset : AbGroupHom Basis.Total Selected.Group
  toSubset .fst x = inclusion .fst x ,
    (cong (Selected.discard .fst) (sym (select-inclusion x))
      ∙ All.complement-annihilates keep (inclusion .fst x))
  toSubset .snd = makeIsGroupHom λ x y → kerGroup≡ Selected.discard (IsGroupHom.pres· (inclusion .snd) x y)

  fromSubset : AbGroupHom Selected.Group Basis.Total
  fromSubset = compGroupHom Selected.inclusion extract

  to-from : (x : Selected.Group .fst) → toSubset .fst (fromSubset .fst x) ≡ x
  to-from x = kerGroup≡ Selected.discard (inclusion-extract (x .fst) ∙ Selected.fixed x)

  from-to : (x : Basis.Total .fst) → fromSubset .fst (toSubset .fst x) ≡ x
  from-to = extract-inclusion

  equivalence : AbGroupEquiv Basis.Total Selected.Group
  equivalence = isoToEquiv (iso (toSubset .fst) (fromSubset .fst) to-from from-to) , toSubset .snd

  on-basis : (i : Index) (a : G .fst)
    → toSubset .fst (Basis.basis i .fst a) .fst ≡ All.basis (i .fst) .fst a
  on-basis i a = refl
