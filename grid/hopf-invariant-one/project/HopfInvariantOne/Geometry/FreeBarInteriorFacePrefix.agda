{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.FreeBarInteriorFacePrefix where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; suc; _+_; isSetℕ)
open import Cubical.Data.Sigma using (Σ-syntax; Σ≡Prop)
import Cubical.Data.FinData.Base as F
import Cubical.Data.List as L
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.TensorProduct
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom; makeIsGroupHom)
import Cubical.Algebra.DirectSum.DirectSumHIT.UniversalProperty as UP
open import HopfInvariantOne.Algebra.AdemRewriting using (BasisWord)
import HopfInvariantOne.Algebra.AdmissibleWords as Deg
import HopfInvariantOne.Algebra.MayTensorWeight as Weight
import HopfInvariantOne.Algebra.CosimplicialDifferential as Add
import HopfInvariantOne.Geometry.GradedStableMilnorBarCochains as G
import HopfInvariantOne.Geometry.StableMilnorBarCoordinates as Bar
import HopfInvariantOne.Geometry.StableNormalizedBarWordPairing as Raw
import HopfInvariantOne.Geometry.ActualBarWordSeparation as Basis
import HopfInvariantOne.Geometry.ActualOperationWordBoundary as Faces
import HopfInvariantOne.Geometry.ActualOperationBarChains as Chains

Letter = Σ[ d ∈ ℕ ] Σ[ z ∈ L.List ℕ ] Deg.degree z ≡ suc d
Row : ℕ → ℕ → Type₀
Row n t = Σ[ letters ∈ (F.Fin n → Letter) ] Weight.sumFin n (λ j → suc (letters j .fst)) ≡ t
private
  push : ∀ {n} {X : Type₀} → X → (F.Fin n → X) → F.Fin (suc n) → X
  push x tail F.zero = x
  push x tail (F.suc j) = tail j

prepend : ∀ {n t} (a : Letter) → Row n t → Row (suc n) (suc (a .fst) + t)
prepend a z = push a (z .fst) , cong (suc (a .fst) +_) (z .snd)

merge : ∀ {n t} → F.Fin n → Row (suc n) t → Row n t
merge i row = (λ j → Faces.shift i q j , Faces.compose i q words j) , Faces.weight i q ∙ row .snd
  where
  q = λ j → row .fst j .fst
  words = λ j → row .fst j .snd

interior : ∀ {n t} (a : Letter) (i : F.Fin n) (row : Row (suc n) t) →
  merge (F.suc i) (prepend a row) ≡ prepend a (merge i row)
interior a i row = Σ≡Prop (λ _ → isSetℕ _ _) (funExt λ { F.zero → refl ; (F.suc j) → refl })

module At (range : G.Cutoffs) where
  private module B (n t : ℕ) = G.In.At range n t using (module P; module Sum; Bar; lists)
  private module W = Faces.In range using (actual; axes)
  private module Ch (n t : ℕ) = Chains.At range n t using (face; boundary; module Face)
  basis-row : ∀ {n t} (q : B.P.Profile n t) → Basis.Labels (B.lists n t q) → Row n t
  basis-row {n} q l = (λ i → q .fst i , W.axes n (q .fst) l i) , q .snd
  cell : ∀ {n t} → Row n t → B.Bar n t .fst
  cell {n} {t} row = B.Sum.basis n t q .fst (Bar.pure (B.lists n t q) (Raw.input (B.lists n t q)
    (W.actual n (q .fst) (λ j → row .fst j .snd))))
    where
    q : B.P.Profile n t
    q = (λ j → row .fst j .fst) , row .snd

  module Prefix (a : ℕ) (θ : BasisWord (suc a)) where
    e = suc a
    letter : Letter
    letter = a , θ .fst , θ .snd .snd
    private
      σ = G.In.slot range a
      head = Raw.One.axis σ (Raw.One.admissible σ θ)
    module In (n t : ℕ) where
      profile : B.P.Profile n t → B.P.Profile (suc n) (e + t)
      profile q = push a (q .fst) , cong (e +_) (q .snd)
      private
        term : (q : B.P.Profile n t) → AbGroupHom (Bar.Bar (B.lists n t q)) (B.Bar (suc n) (e + t))
        term q = compGroupHom ((head ⊗_) , makeIsGroupHom (⊗DistR+⊗ {AGr = Bar.Slot.R.H σ} {BGr = Bar.Bar (B.lists n t q)} head))
          (B.Sum.basis (suc n) (e + t) (profile q))
      prefix : AbGroupHom (B.Bar n t) (B.Bar (suc n) (e + t))
      prefix = UP.⊕HIT→H-hom (B.P.Profile n t) (B.Sum.Carrier n t) (B.Sum.structure n t) (B.Bar (suc n) (e + t)) term
      on-row : (row : Row n t) → prefix .fst (cell row) ≡ cell (prepend letter row)
      on-row row = cong (cell {n = suc n} {t = e + t}) (Σ≡Prop (λ _ → isSetℕ _ _) {u = left} {v = prepend letter row} (funExt same))
        where
        deg : F.Fin (suc n) → ℕ
        deg = push a (λ j → row .fst j .fst)
        raw : Faces.Tuple (suc n) deg
        raw F.zero = θ .fst , θ .snd .snd
        raw (F.suc j) = row .fst j .snd
        left : Row (suc n) (e + t)
        left = (λ j → deg j , raw j) , cong (e +_) (row .snd)
        same : (j : F.Fin (suc n)) → left .fst j ≡ prepend letter row .fst j
        same F.zero = refl
        same (F.suc j) = refl
    module Face (n t : ℕ) (i : F.Fin n) where
      abstract
        commutes : (z : B.Bar (suc n) t .fst) → Ch.face (suc n) (e + t) (F.suc i) .fst (In.prefix (suc n) t .fst z)
          ≡ In.prefix n t .fst (Ch.face n t i .fst z)
        commutes z = cong (λ h → h .fst z) (Basis.Total.Into.separates range (suc n) t (B.Bar (suc n) (e + t))
          (compGroupHom (In.prefix (suc n) t) (Ch.face (suc n) (e + t) (F.suc i)))
          (compGroupHom (Ch.face n t i) (In.prefix n t)) agrees)
          where
          agrees : ∀ q l → Ch.face (suc n) (e + t) (F.suc i) .fst
            (In.prefix (suc n) t .fst (B.Sum.basis (suc n) t q .fst (Basis.axis (B.lists (suc n) t q) l)))
            ≡ In.prefix n t .fst (Ch.face n t i .fst (B.Sum.basis (suc n) t q .fst (Basis.axis (B.lists (suc n) t q) l)))
          agrees q l = Ch.Face.on-words (suc n) (e + t) (F.suc i) (In.profile (suc n) t q) (θ , l)
            ∙ cong (λ u → cell {n = suc n} {t = e + t} (merge {n = suc n} {t = e + t} (F.suc i) u)) joined
            ∙ cong (cell {n = suc n} {t = e + t}) (interior {n = n} {t = t} letter i row)
            ∙ sym (In.on-row n t (merge i row)) ∙ sym (cong (In.prefix n t .fst) (Ch.Face.on-words n t i q l))
            where
            row : Row (suc n) t
            row = basis-row {n = suc n} {t = t} q l
            joined : basis-row {n = suc (suc n)} {t = e + t} (In.profile (suc n) t q) (θ , l) ≡ prepend letter row
            joined = Σ≡Prop (λ _ → isSetℕ _ _) {u = basis-row {n = suc (suc n)} {t = e + t} (In.profile (suc n) t q) (θ , l)} {v = prepend letter row} (funExt λ { F.zero → refl ; (F.suc j) → refl })
    module Boundary (n t : ℕ) where
      private module K = AbGroupStr (B.Bar (suc n) (e + t) .snd)
      -- Only the initial merge changes the leading coefficient.
      decompose : (z : B.Bar (suc n) t .fst) → Ch.boundary (suc n) (e + t) .fst (In.prefix (suc n) t .fst z) ≡
        Ch.face (suc n) (e + t) F.zero .fst (In.prefix (suc n) t .fst z) K.+ In.prefix n t .fst (Ch.boundary n t .fst z)
      decompose z = cong (K._+_ _) (Add.Summation.sum-cong (B.Bar (suc n) (e + t)) n _ _
          (λ i → Face.commutes n t i z) ∙ sym (Add.HomSummation.preserves-sum (In.prefix n t) n (λ i → Ch.face n t i .fst z)))
