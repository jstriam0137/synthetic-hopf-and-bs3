{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ProbeFreeSpecialize where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Unit using (tt)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open IsGroupHom

-- Restricting the free family along z = 0 recovers the loop family
-- with three inputs. Keep the pointed equality so the chosen lift
-- through the first two equations can also be compared.
open import Cubical.Foundations.Pointed.Fiber using (fiber∙)
open import Cubical.Foundations.GroupoidLaws using (rUnit)
open import Cubical.Data.Fin.Base using (Fin)
open import Cubical.HITs.Susp.Base using (north; south; merid)
open import HopfInvariantOne.Geometry.CircleSuspensionStability using (cup-loop)
open import MarkedAdjointBoundary using (boundary; adj; pre; suspend)
open import ProbeFreeDomain using (B; L; x; v; w; insert)
import ProbeFreeEntry as E
import ProjectiveAxisSupport
import LoopFamilyReadout as F
import LoopIncidence

private module A = ProjectiveAxisSupport.On L (x ∘∙ insert) (v ∘∙ insert) (w ∘∙ insert) using (entry)
private module T₁ = F.At L A.entry using (v)
private module T₀ = F.At B E.entry using (v)

private
  at : (u : typ L) (i : Fin 11) → fst (E.entry (fst i)) (fst insert u) ≡ fst (A.entry (fst i)) u
  at u (0 , tt) = refl
  at u (1 , tt) = refl
  at u (2 , tt) = refl
  at u (3 , tt) = refl
  at u (4 , tt) = refl
  at u (5 , tt) = refl
  at u (6 , tt) = refl
  at u (7 , tt) = refl
  at u (8 , tt) = refl
  at u (9 , tt) = refl
  at u (10 , tt) = refl

  along : T₀.v ∘∙ suspend insert ≡ T₁.v
  fst (along i) north = pt F.L
  fst (along i) south = pt F.L
  fst (along i) (merid u j) k = cup-loop (F.d (fst k)) (at u k i) j
  snd (along i) = rUnit refl (~ i)

module Over {X : Pointed₀} (p : X →∙ F.L) where
  private module M = LoopIncidence.Along {U = L} p T₁.v using (j)
  j : B →∙ fiber∙ p
  j = boundary p ∘∙ adj T₀.v
  abstract
    specializes : j ∘∙ insert ≡ M.j
    specializes = ∘∙-assoc (boundary p) (adj T₀.v) insert
      ∙ cong (boundary p ∘∙_) (pre T₀.v insert ∙ cong adj along)
