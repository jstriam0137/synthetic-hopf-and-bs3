{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Continuation.ProductWordDiagonal where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Transport using (substComposite)
open import Cubical.Data.Bool using (true)
open import Cubical.Data.Sigma using (Σ≡Prop)
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_; +-zero; isSetℕ)
open import Cubical.Relation.Nullary using (¬_)
import Cubical.Data.Empty as Empty
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.TensorProduct using (_⊗_; inducedHom⨂)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom; idGroupHom)
import HopfInvariantOne.Algebra.BarCutDegreePartitions as Part
import HopfInvariantOne.Geometry.ActualOperationFreeBar as Bar
import HopfInvariantOne.Geometry.BarCoefficientPrefixLinearity as Prefix
import HopfInvariantOne.Geometry.GradedStableMilnorBarCochains as G
import HopfInvariantOne.Geometry.NormalizedBarWordCut as Cuts
import HopfInvariantOne.Geometry.StableCoefficientBasisTest as Basis
import HopfInvariantOne.Geometry.StableOperationGradedProduct as Op
import HopfInvariantOne.Continuation.ProductCartan as Cartan
import HopfInvariantOne.Continuation.ProductPartition as P
open import HopfInvariantOne.Continuation.ProductWords as Words
  using (Tape; nil; cons; weight; join; addition)

module At (range : G.Cutoffs) where
  private
    module B = Bar.In range using (B; unit-leading)
    module W = Words.At range using (index; cell; cast; prefix)
    module C = Cartan.In range using (normalize; Normal; module Words; module Letter)
    module Raw = Cuts.In range using (start; start-unit; start-positive; Cuts; module Advance)

  cut : (p q : ℕ) → Raw.Cuts p q
  cut zero q = Raw.start q
  cut (suc p) q = Raw.Advance.hom p q (cut p q)

  reduced : (p q i j : ℕ) → AbGroupHom (B.B (i + j) (p + q)) (C.Normal p q i j)
  reduced p q i j = compGroupHom (cut p q i j) (C.normalize p q i j)

  misses : ∀ {p q} (u : Tape p) (v : Tape q) (i j : ℕ)
    (total : weight (join u v) ≡ i + j) → ¬ (weight u ≡ i)
    → reduced p q i j .fst (W.cell (join u v) total) ≡ AbGroupStr.0g (C.Normal p q i j .snd)
  misses nil v zero j total ne = Empty.rec (ne refl)
  misses {q = q} nil v (suc i) j total ne = cong (λ f → C.normalize 0 q (suc i) j .fst (f .fst (W.cell v total)))
    (Raw.start-positive q i j) ∙ IsGroupHom.pres1 (C.normalize 0 q (suc i) j .snd)
  misses {suc p} {q} (cons a θ u) v i j total ne = S.deconcatenate
    ∙ P.Select.component-zero (C.Normal (suc p) q i j) i e S.Split.read vanished
    where
    e = suc a
    rest = join u v
    module S = C.Words.On p q (cut p q) i j (W.index (cons a θ rest) total)
    vanished : (s : Part.Split i) → S.Split.read s ≡ AbGroupStr.0g (C.Normal (suc p) q i j .snd)
    vanished s = S.Split.normalized-zero s λ ok →
      let g = s .snd .fst
          r = Part.At.remainder {e = e} {t = weight rest} total s (0 , j , refl) ok
      in cong (reduced p q g j .fst) (W.cast rest refl r r)
        ∙ misses u v g j r (λ eq → ne (cong₂ _+_ (ok ∙ +-zero (s .fst)) eq ∙ s .snd .snd))

  matches : ∀ {p q} (u : Tape p) (v : Tape q) (total : weight (join u v) ≡ weight u + weight v)
    → reduced p q (weight u) (weight v) .fst (W.cell (join u v) total)
      ≡ _⊗_ {AGr = B.B (weight u) p} {BGr = B.B (weight v) q} (W.cell u refl) (W.cell v refl)
  matches {q = q} nil v total = cong (C.normalize 0 q 0 (weight v) .fst) (Raw.start-unit q (weight v) (W.cell v total))
    ∙ cong₂ (_⊗_ {AGr = B.B 0 0} {BGr = B.B (weight v) q})
      (cong (λ profile → G.In.At.Sum.basis range 0 0 profile .fst true)
        (Σ≡Prop (λ _ → isSetℕ _ _) (funExt λ ())))
      (cong (W.cell v) (isSetℕ _ _ total refl))
  matches {suc p} {q} (cons a θ u) v total =
    S.deconcatenate ∙ P.Select.component-at N i s S.Split.read ∙ S.Split.matches s ok
    ∙ substRefl {B = λ l → C.Normal (suc p) q l j .fst} {x = i} _
    ∙ cong (inducedHom⨂ m idGroupHom .fst) (cong (reduced p q g j .fst) (W.cast rest refl r r)
                                            ∙ matches u v r)
    ∙ cong (λ z → _⊗_ {AGr = B.B i (suc p)} {BGr = B.B j q} z (W.cell v refl)) prepended
    where
    e = suc a
    g = weight u
    j = weight v
    i = e + g
    rest = join u v
    module S = C.Words.On p q (cut p q) i j (W.index (cons a θ rest) total)
    N = C.Normal (suc p) q i j
    s : Part.Split i
    s = e , g , refl
    ok = sym (+-zero e)
    r = Part.At.remainder {e = e} {t = weight rest} total s (0 , j , refl) ok
    word = Basis.word e θ
    A = λ l → Op.Operations l .fst
    operation = subst A (+-zero e) (subst A ok word)
    m = Prefix.At.coefficients range a g p .fst operation
    correct : operation ≡ word
    correct = sym (substComposite A ok (+-zero e) word)
      ∙ cong (λ z → subst A z word) (isSetℕ _ _ _ refl) ∙ substRefl {B = A} {x = e} word
    prepended : m .fst (W.cell u refl) ≡ W.cell (cons a θ u) refl
    prepended = cong (λ z → Prefix.At.coefficients range a g p .fst z .fst (W.cell u refl)) correct
      ∙ cong (λ f → f .fst (W.cell u refl)) (Prefix.At.on-basis range a g p θ)
      ∙ W.prefix a θ u refl
