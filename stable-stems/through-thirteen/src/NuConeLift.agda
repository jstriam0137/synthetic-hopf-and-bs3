{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module NuConeLift where

-- An extension of η over the Moore space represents the full ninth
-- stem. Lift its eighth suspension as a single map into the two-cell
-- complex. This preserves all group relations at once.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Foundations.GroupoidLaws using (rUnit)
open import Cubical.Data.Nat.Base using (ℕ; zero; suc; _+_)
open import Cubical.Data.Sigma using (ΣPathP)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.HITs.Susp using (suspFun∙)
import Cubical.HITs.Pushout.Base as P
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom)
open import Cubical.Homotopy.Group.SuspensionMap using (suspMapπ'Hom)
open import Cubical.Algebra.Group.Morphisms using (GroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom; idGroupHom)
open import SuspendedClasses using (S; up∙; normalize; compose-class)
open import StableStems.Range using (module Stem)
open import LowProducts using (ν)
open import MooreEta using (M; H; first; module C)
open import NinthStemCandidate using (module Bracket)
import HigherStems.TodaCofiber as Toda
import ThirteenCells as Cells
import NuConeMoore
open ST using (∣_∣₂)

suspend : (X : Pointed₀) (n k : ℕ) → GroupHom (π'Gr n X) (π'Gr (k + n) (S k X))
suspend X n zero = idGroupHom
suspend X n (suc k) = compGroupHom (suspend X n k) (suspMapπ'Hom (k + n))

rep : {X : Pointed₀} (n k : ℕ) (g : S₊∙ (suc n) →∙ X) → S₊∙ (suc (k + n)) →∙ S k X
rep n zero g = g
rep n (suc k) g = suspFun∙ (fst (rep n k g))

opaque
  on-map : {X : Pointed₀} (n k : ℕ) (g : S₊∙ (suc n) →∙ X) →
    fst (suspend X n k) ∣ g ∣₂ ≡ ∣ rep n k g ∣₂
  on-map n zero g = refl
  on-map n (suc k) g = cong (fst (suspMapπ'Hom (k + n))) (on-map n k g)
    ∙ cong ∣_∣₂ (sym (normalize (k + n) (rep n k g)))

  natural : {X Y : Pointed₀} (n : ℕ) (f : X →∙ Y) (x : fst (π'Gr n X)) →
    fst (suspend Y n 8) (fst (π'∘∙Hom n f) x) ≡
      fst (π'∘∙Hom (8 + n) (up∙ 8 f)) (fst (suspend X n 8) x)
  natural n f = ST.elim (λ _ → ST.isSetPathImplicit) λ g →
    on-map n 8 (f ∘∙ g) ∙ compose-class 8 f g
    ∙ cong (fst (π'∘∙Hom (8 + n) (up∙ 8 f))) (sym (on-map n 8 g))

module At (f : S₊∙ 18 →∙ S₊∙ 15) where
  module A = Cells.At f
  module Over (p : Bracket.LeftNull) where
    u = C.extension p
    module R = Toda.For (idfun∙ (S₊∙ 15)) f (up∙ 7 u)

    opaque
      exists : T.∥ R.Bracket.RightNull ∥₁
      exists = Iso.fun (ST.PathIdTrunc₀Iso {a = f ∘∙ up∙ 7 u} {b = const∙ _ _})
        (isContr→isProp NuConeMoore.trivial _ _)

      collapse : A.q ≡ R.collapse
      collapse = ΣPathP (funExt (λ { (P.inl _) → refl ; (P.inr x) → refl ; (P.push x i) → refl }) , refl)

      projects : (h : R.Bracket.RightNull) → A.q ∘∙ R.coextension h ≡ up∙ 8 u
      projects h = cong (_∘∙ R.coextension h) collapse ∙ R.coextension-collapse h

  Choice = Σ[ p ∈ Bracket.LeftNull ] Over.R.Bracket.RightNull p

  opaque
    possible : T.∥ Choice ∥₁
    possible = T.rec T.squash₁ (λ p → T.map (p ,_) (Over.exists p)) first

  map : Choice → S 8 M →∙ A.Cν
  map (p , h) = Over.R.coextension p h

  opaque
    project : (c : Choice) → A.q ∘∙ map c ≡ up∙ 8 (C.extension (fst c))
    project (p , h) = Over.projects p h

open At (ν 10) public
