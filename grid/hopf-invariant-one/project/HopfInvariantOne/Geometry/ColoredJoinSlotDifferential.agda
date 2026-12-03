{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.ColoredJoinSlotDifferential where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ; zero; suc)
open import Cubical.Data.Nat.Properties using (discreteℕ; isSetℕ)
open import Cubical.Data.List.Base using (List)
import Cubical.Data.Vec.Base as V
import Cubical.Data.FinData.Base as F
import Cubical.Data.Empty as Empty
open import Cubical.Relation.Nullary using (yes; no)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.Pi using (ΠAbGroup)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (makeIsGroupHom)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomFun)
open import HopfInvariantOne.Algebra.ColoredMarkedGaps using (Subset)
open import HopfInvariantOne.Algebra.ColoredCobarNormalizedMap using (Slot)
import HopfInvariantOne.Algebra.ColoredCobarSubsetRows as Rows
import HopfInvariantOne.Geometry.ColoredJoinSubsetDifferential as Order
import HopfInvariantOne.Geometry.ColoredJoinMarkedSubsets as Ord
import HopfInvariantOne.Geometry.ColoredJoinFiniteFaceMatrix as Matrix

module At (B : Type₀) (b₀ : B) (m s t : ℕ) (A : Type₀) (combine : A → A → List A) (Vg : AbGroup ℓ-zero)
  (twice : ∀ x → AbGroupStr._+_ (Vg .snd) x x ≡ AbGroupStr.0g (Vg .snd)) where
  module O = Order.At B b₀ m s t using (module S; module U; module G; formula)
  module R = Rows.At A combine Vg twice
  module C = R.AtColor m zero
  module I = R.I
  T : ℕ → AbGroup ℓ-zero
  T k = ΠAbGroup {X = V.Vec (Slot A) k} (λ _ → Vg)
  open AbGroupStr (Vg .snd) using (0g; _+_)
  private
    sum-hom : (X : AbGroup ℓ-zero) (h : AbGroupHom X Vg) (n : ℕ) (f : F.Fin n → X .fst)
      → h .fst (Matrix.Sum.total X n f) ≡ I.S.sumFin n (λ i → h .fst (f i))
    sum-hom X h zero f = IsGroupHom.pres1 (h .snd)
    sum-hom X h (suc n) f = IsGroupHom.pres· (h .snd) (f F.zero) (Matrix.Sum.total X n (λ i → f (F.suc i)))
      ∙ cong (h .fst (f F.zero) +_) (sum-hom X h n (λ i → f (F.suc i)))

  module Coefficients (source : AbGroupHom O.S.S.A (T s)) (target : AbGroupHom O.U.S.A (T (suc s)))
    (face-read : (i : F.Fin (suc (suc s))) (x : O.S.S.A .fst) (us : V.Vec (Slot A) (suc s))
      → target .fst (coHomFun t (O.U.S.J.P.A.face i) x) us ≡ I.face i (source .fst x) us) where
    read : O.S.S.Y .fst → (p : Subset m (suc s)) → T s .fst
    read x p = source .fst (O.S.coordinates .fst .fst x p)
    private
      Out : ℕ → Type₀
      Out k = Subset m (suc k) → T k .fst
      place : Out s → C.Family
      place f k with discreteℕ s k
      ... | yes e = subst Out e f
      ... | no _ = λ _ _ → 0g
      place-same : ∀ f → place f s ≡ f
      place-same f with discreteℕ s s
      ... | yes e = cong (λ p → subst Out p f) (isSetℕ s s e refl) ∙ substRefl {B = Out} f
      ... | no ne = Empty.rec (ne refl)
      evaluate : ∀ us → AbGroupHom O.U.S.A Vg
      evaluate us .fst x = target .fst x us
      evaluate us .snd = makeIsGroupHom (λ x y → funExt⁻ (IsGroupHom.pres· (target .snd) x y) us)

    coefficient-matrix : ∀ x p us → target .fst (O.U.coordinates .fst .fst (O.G.differential .fst x) p) us
      ≡ I.S.sumFin (suc (suc s)) (λ i → I.face i (read x (Ord.drop-vertex p i)) us)
    coefficient-matrix x p us = cong (evaluate us .fst) (O.formula x p)
      ∙ sum-hom O.U.S.A (evaluate us) (suc (suc s)) (λ i → coHomFun t (O.U.S.J.P.A.face i)
        (O.S.coordinates .fst .fst x (Ord.drop-vertex p i)))
      ∙ I.S.sum-cong (suc (suc s)) _ _ (λ i → face-read i (O.S.coordinates .fst .fst x (Ord.drop-vertex p i)) us)

    extend : O.S.S.Y .fst → I.D.C
    extend x = C.extend (place (read x))
    reads-source : ∀ x p us → I.read (extend x) (Rows.enumerate 0 p) us ≡ read x p us
    reads-source x p us = C.restriction (place (read x)) p us ∙ cong (λ y → y p us) (place-same (read x))

    actual-cobar : ∀ x p us → target .fst (O.U.coordinates .fst .fst (O.G.differential .fst x) p) us
      ≡ I.read (I.D.δ (extend x)) (Rows.enumerate 0 p) us
    actual-cobar x p us = coefficient-matrix x p us
      ∙ cong (λ f → I.S.sumFin (suc (suc s)) (λ i → I.face i (f (Ord.drop-vertex p i)) us)) (sym (place-same (read x)))
      ∙ sym (C.differential (place (read x)) p us)
