{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Continuation.ProductCartan where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_; +-zero; +-comm; discreteℕ; isSetℕ)
open import Cubical.Data.Bool using (true)
open import Cubical.Relation.Nullary using (yes; no; ¬_)
import Cubical.Data.Empty as Empty
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.TensorProduct using (_⨂_; _⊗_; inducedHom⨂; ⊗AnnihilR)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (idGroupHom; trivGroupHom; compGroupHom)
import HopfInvariantOne.Algebra.BarCutDegreePartitions as Part
import HopfInvariantOne.Algebra.GradedAbelianTransport as Grade
import HopfInvariantOne.Comparison.TensorEquivalences as Tensor
import HopfInvariantOne.Geometry.ActualOperationFreeBar as Bar
import HopfInvariantOne.Geometry.BarCoefficientPrefixLinearity as Prefix
import HopfInvariantOne.Geometry.GradedActualBarCup as Axes
import HopfInvariantOne.Geometry.GradedStableMilnorBarCochains as G
import HopfInvariantOne.Geometry.NativeGradedBarEvaluation as Act
import HopfInvariantOne.Geometry.NormalizedBarAxisTail as Head
import HopfInvariantOne.Geometry.NormalizedBarFrontLetter as Front
import HopfInvariantOne.Geometry.NormalizedBarFrontTensorStep as Step
import HopfInvariantOne.Geometry.NormalizedBarWordCut as WordCut
import HopfInvariantOne.Geometry.NormalizedCartanLeadingEvaluation as Norm
import HopfInvariantOne.Geometry.StableCartanCoproductCounits as Counit
import HopfInvariantOne.Geometry.StableOperationCartanCoproduct as Cartan
import HopfInvariantOne.Geometry.StableOperationGradedProduct as Op
import HopfInvariantOne.Geometry.StableReducedOperationUnit as Unit
import HopfInvariantOne.Continuation.ProductPartition as P
import HopfInvariantOne.Continuation.ProductTensorTransport as Move

module In (range : G.Cutoffs) where
  private
    module B = Bar.In range using (B; free-leading)
    module C = WordCut.In range using (Output; Cuts; module Advance)

  Normal : (p q i j : ℕ) → AbGroup ℓ-zero
  Normal p q i j = B.B i p ⨂ B.B j q

  normalize : (p q i j : ℕ) → AbGroupHom (C.Output p q i j) (Normal p q i j)
  normalize p q i j = inducedHom⨂ idGroupHom (Norm.In.Row.project range q j)

  module Letter (p q g h i : ℕ) where
    private
      module D = Step.At range p q g h using (module Component)
      module A = Act.At range q using (Y; eval; extract; cast; tag; unit)
      module R = Norm.In.Row range q using (project; positive)
      module F = Front.In.Step range p q g h

    positive : (j : ℕ) (a : Op.Operations (i + suc j) .fst)
      (w : C.Output p q g h .fst)
      → normalize (suc p) q (i + g) (h + suc j) .fst (D.Component.after i (suc j) a .fst w)
        ≡ AbGroupStr.0g (Normal (suc p) q (i + g) (h + suc j) .snd)
    positive j a = Tensor.hom-ext (compGroupHom (L.after a) π) trivGroupHom pure
      where
      module L = D.Component i (suc j)
      π = normalize (suc p) q (i + g) (h + suc j)
      pure : (x : B.B g p .fst) (z : B.free-leading h q .fst)
        → π .fst (L.after a .fst (x ⊗ z)) ≡ AbGroupStr.0g (Normal (suc p) q (i + g) (h + suc j) .snd)
      pure x z = cong (π .fst) (L.Pure.computes x z a)
        ∙ Tensor.hom-ext (compGroupHom K.letter π) trivGroupHom
          (λ u v → cong (_⊗_ {AGr = B.B (i + g) (suc p)} {BGr = B.B (h + suc j) q}
                               (F.reduced-prefix x z i .fst u)) (R.positive h j v z)
            ∙ ⊗AnnihilR _) (Cartan.At.coproduct i (suc j) .fst a)
        where module K = F.InDegree x z i (suc j)

    prepend : (c : ℕ) → Op.Operations c .fst → AbGroupHom (B.B g p) (B.B (c + g) (suc p))
    prepend zero a = trivGroupHom
    prepend (suc c) a = Prefix.At.coefficients range c g p .fst a

    private
      on-prefix : (c : ℕ) (a : Op.Operations c .fst)
        (x : B.B g p .fst) (z : B.free-leading h q .fst)
        → F.reduced-prefix x z c .fst a ≡ prepend c a .fst x
      on-prefix zero a x z = refl
      on-prefix (suc c) a x z = refl

    read-unit : AbGroupHom (D.Component.Output i 0) (Normal (suc p) q (i + g) h)
    read-unit = inducedHom⨂ idGroupHom (compGroupHom (Grade.At.hom A.Y (+-zero h)) (R.project h))

    scalar : (a : Op.Operations (i + 0) .fst) (w : C.Output p q g h .fst)
      → read-unit .fst (D.Component.after i 0 a .fst w)
        ≡ inducedHom⨂ (prepend i (subst (λ d → Op.Operations d .fst) (+-zero i) a)) (R.project h) .fst w
    scalar a = Tensor.hom-ext (compGroupHom (L.after a) read-unit)
      (inducedHom⨂ (prepend i a') (R.project h)) pure
      where
      module L = D.Component i 0
      a' = subst (λ d → Op.Operations d .fst) (+-zero i) a
      pure : (x : B.B g p .fst) (z : B.free-leading h q .fst)
        → read-unit .fst (L.after a .fst (x ⊗ z)) ≡ prepend i a' .fst x ⊗ R.project h .fst z
      pure x z = cong (read-unit .fst) (L.Pure.computes x z a)
        ∙ cong (λ u → read-unit .fst (F.InDegree.letter x z i 0 .fst u)) (Counit.At.right i a)
        ∙ cong₂ (_⊗_ {AGr = B.B (i + g) (suc p)} {BGr = B.B h q})
          (on-prefix i a' x z)
          (cong (R.project h .fst) (A.extract (sym (A.cast (+-zero h) (A.eval h 0 z .fst Unit.unit))
                                               ∙ A.unit (A.tag h z))))

  module Words (p q : ℕ) (prior : C.Cuts p q) (i j : ℕ) where
    private
      n = p + q
      d = i + j
      module W = C.Advance p q prior i j
      module X = Axes.In.At range (suc n) d using (I; axis)
      H = C.Output (suc p) q i j
      N = Normal (suc p) q i j
      π = normalize (suc p) q i j
      module Sum = P.Sum H N π

    module On (v : X.I) where
      private
        module T = Head.At range n d v
        module Wv = W.Word v

      positive-piece : (s : Part.Split i) (k h : ℕ) (u : suc k + h ≡ j)
        → π .fst (Wv.Piece.value s (suc k , h , u)) ≡ AbGroupStr.0g (N .snd)
      positive-piece s k h u with discreteℕ T.e (s .fst + suc k)
      ... | no _ = IsGroupHom.pres1 (π .snd)
      ... | yes ok = P.regrade-zero (C.Output (suc p) q i) (Normal (suc p) q i)
        (normalize (suc p) q i) (+-comm h (suc k) ∙ u) _
        (P.regrade-zero (λ l → C.Output (suc p) q l (h + suc k))
                        (λ l → Normal (suc p) q l (h + suc k))
                        (λ l → normalize (suc p) q l (h + suc k)) (s .snd .snd) _
                        (Letter.positive p q (s .snd .fst) h (s .fst) k
                          (subst (λ l → Op.Operations l .fst) ok T.leading)
                          (prior (s .snd .fst) h .fst
                            (subst (λ l → B.B l n .fst)
                              (Part.At.remainder {e = T.e} {t = T.t} T.degree s (suc k , h , u) ok) T.tail))))

      -- Only the right scalar survives the entire recursively computed cut.
      axis : π .fst (W.hom .fst (X.axis v))
        ≡ Part.sum N i (λ s → π .fst (Wv.Piece.value s (0 , j , refl)))
      axis = cong (π .fst) (W.on-word v)
        ∙ Sum.map-sum i _ _ (λ s → Sum.keep-first j (Wv.Piece.value s) (positive-piece s))

      private
        term : Part.Split i → N .fst
        term s = π .fst (Wv.Piece.value s (0 , j , refl))
        miss : (s : Part.Split i) → ¬ (T.e ≡ s .fst) → term s ≡ AbGroupStr.0g (N .snd)
        miss s ne with discreteℕ T.e (s .fst + 0)
        ... | yes eq = Empty.rec (ne (eq ∙ +-zero (s .fst)))
        ... | no _ = IsGroupHom.pres1 (π .snd)

      single-cut : π .fst (W.hom .fst (X.axis v)) ≡ P.Select.component N i T.e term
      single-cut = axis ∙ P.Select.unique N i T.e term miss

      -- Evaluate the surviving summand using only the preceding normalized
      -- cut, followed by tensoring a new left letter. No coproduct or
      -- action on the arbitrary right intermediate tensor remains.
      module Split (s : Part.Split i) where
        private
          c = s .fst
          g = s .snd .fst
          module L = Letter p q g j c
          module D = Step.At.Component range p q g j c 0
          module R = Norm.In.Row range q using (project)
          module M = Move.At (λ l → B.B l (suc p)) (λ r → B.free-leading r q) (λ r → B.B r q) R.project
          a : (ok : T.e ≡ c + 0) → Op.Operations (c + 0) .fst
          a ok = subst (λ u → Op.Operations u .fst) ok T.leading
          letter : (ok : T.e ≡ c + 0) → AbGroupHom (B.B g p) (B.B (c + g) (suc p))
          letter ok = L.prepend c (subst (λ u → Op.Operations u .fst) (+-zero c) (a ok))
          tail : (ok : T.e ≡ c + 0) → B.B (g + j) n .fst
          tail ok = subst (λ l → B.B l n .fst)
            (Part.At.remainder {e = T.e} {t = T.t} T.degree s (0 , j , refl) ok) T.tail
          w : (ok : T.e ≡ c + 0) → C.Output p q g j .fst
          w ok = prior g j .fst (tail ok)
          add-letter : (ok : T.e ≡ c + 0) → N .fst
          add-letter ok = subst (λ l → Normal (suc p) q l j .fst) (s .snd .snd)
            (inducedHom⨂ (letter ok) idGroupHom .fst (normalize p q g j .fst (w ok)))
          scalar-path : (ok : T.e ≡ c + 0) → π .fst (Wv.Piece.on-match s (0 , j , refl) ok) ≡ add-letter ok
          scalar-path ok = M.slide (s .snd .snd) end v'
            ∙ cong (subst (λ l → Normal (suc p) q l j .fst) (s .snd .snd))
              (cong (λ β → inducedHom⨂ {A = B.B (c + g) (suc p)} idGroupHom
                (compGroupHom (Grade.At.hom (λ r → B.free-leading r q) β) (R.project j)) .fst v')
                (isSetℕ _ _ end (+-zero j))
              ∙ L.scalar (a ok) (w ok)
              ∙ Tensor.hom-ext (inducedHom⨂ (letter ok) (R.project j))
                (compGroupHom (normalize p q g j) (inducedHom⨂ (letter ok) idGroupHom))
                (λ x z → refl) (w ok))
            where
            end = +-comm j 0 ∙ refl
            v' = D.after (a ok) .fst (w ok)
        read : N .fst
        read with discreteℕ T.e (c + 0)
        ... | yes ok = add-letter ok
        ... | no _ = AbGroupStr.0g (N .snd)
        agrees : term s ≡ read
        agrees with discreteℕ T.e (c + 0)
        ... | yes ok = scalar-path ok
        ... | no _ = IsGroupHom.pres1 (π .snd)

        misses : ¬ (T.e ≡ c + 0) → read ≡ AbGroupStr.0g (N .snd)
        misses ne with discreteℕ T.e (c + 0)
        ... | yes ok = Empty.rec (ne ok)
        ... | no _ = refl

        matches : (ok : T.e ≡ c + 0) → read ≡ add-letter ok
        matches ok with discreteℕ T.e (c + 0)
        ... | yes ok' = cong add-letter (isSetℕ _ _ ok' ok)
        ... | no ne = Empty.rec (ne ok)

        normalized-zero : ((ok : T.e ≡ c + 0)
          → normalize p q g j .fst (w ok) ≡ AbGroupStr.0g (Normal p q g j .snd))
          → read ≡ AbGroupStr.0g (N .snd)
        normalized-zero kills with discreteℕ T.e (c + 0)
        ... | no _ = refl
        ... | yes ok = P.regrade-zero (λ l → Normal (suc p) q l j) (λ l → Normal (suc p) q l j)
          (λ _ → idGroupHom) (s .snd .snd) (m .fst (normalize p q g j .fst (w ok)))
          (cong (m .fst) (kills ok) ∙ IsGroupHom.pres1 (m .snd))
          where m = inducedHom⨂ (letter ok) idGroupHom

        zero-tail : prior g j ≡ trivGroupHom → read ≡ AbGroupStr.0g (N .snd)
        zero-tail eq with discreteℕ T.e (c + 0)
        ... | no _ = refl
        ... | yes ok = P.regrade-zero (λ l → Normal (suc p) q l j) (λ l → Normal (suc p) q l j)
          (λ _ → idGroupHom) (s .snd .snd) (m .fst (w ok))
          (cong (m .fst) (cong (λ f → f .fst (tail ok)) eq) ∙ IsGroupHom.pres1 (m .snd))
          where m = compGroupHom (normalize p q g j) (inducedHom⨂ (letter ok) idGroupHom)

      deconcatenate : π .fst (W.hom .fst (X.axis v))
        ≡ P.Select.component N i T.e Split.read
      deconcatenate = single-cut ∙ P.Select.component-cong N i T.e term Split.read Split.agrees

  -- At the first cut the surviving letter must take the entire left degree.
  module First (q i j : ℕ) (v : Axes.In.At.I range (suc q) (i + j)) where
    private
      module D = Words 0 q (WordCut.In.start range q) i j
      module S = D.On v
      e = Head.At.e range q (i + j) v
      T = Normal 1 q i j
    off-degree : ¬ (e ≡ i) →
      normalize 1 q i j .fst (WordCut.In.Depth.first range q i j .fst (Axes.In.At.axis range (suc q) (i + j) v))
      ≡ AbGroupStr.0g (T .snd)
    off-degree ne = cong (λ h → normalize 1 q i j .fst (h .fst (Axes.In.At.axis range (suc q) (i + j) v)))
        (WordCut.In.Depth.first-step range q i j)
      ∙ S.deconcatenate ∙ P.Select.component-zero T i e S.Split.read vanished
      where
      vanished : (s : Part.Split i) → S.Split.read s ≡ AbGroupStr.0g (T .snd)
      vanished s@(c , zero , eq) = S.Split.misses s (λ ok → ne (ok ∙ eq))
      vanished s@(c , suc g , eq) = S.Split.zero-tail s (WordCut.In.start-positive range q g j)

    module Match (eq : e ≡ i) where
      private
        module H = Head.At range q (i + j) v
        module L = Letter 0 q 0 j i
        s₀ : Part.Split i
        s₀ = i , 0 , +-zero i
        ok = eq ∙ sym (+-zero i)
        a = subst (λ l → Op.Operations l .fst) (+-zero i)
              (subst (λ l → Op.Operations l .fst) ok H.leading)
        m = L.prepend i a
        empty-word : B.B 0 0 .fst
        empty-word = G.In.At.Sum.basis range 0 0 ((λ ()) , refl) .fst true
      head : B.B i 1 .fst
      head = subst (λ l → B.B l 1 .fst) (+-zero i) (m .fst empty-word)
      tail : B.B j q .fst
      tail = subst (λ l → B.B l q .fst)
        (Part.At.remainder {e = H.e} {t = H.t} H.degree s₀ (0 , j , refl) ok) H.tail
      on-degree :
        normalize 1 q i j .fst (WordCut.In.Depth.first range q i j .fst (Axes.In.At.axis range (suc q) (i + j) v))
        ≡ _⊗_ {AGr = B.B i 1} {BGr = B.B j q} head tail
      on-degree = cong (λ h → normalize 1 q i j .fst (h .fst (Axes.In.At.axis range (suc q) (i + j) v)))
          (WordCut.In.Depth.first-step range q i j)
        ∙ S.deconcatenate ∙ cong (λ k → P.Select.component T i k S.Split.read) eq
        ∙ P.Select.component-last T i S.Split.read ∙ S.Split.matches s₀ ok
        ∙ cong (subst (λ l → Normal 1 q l j .fst) (+-zero i))
          (cong (compGroupHom (normalize 0 q 0 j) (inducedHom⨂ m idGroupHom) .fst)
            (WordCut.In.start-unit range q j tail))
        ∙ Move.pure-left (λ l → B.B l 1) (B.B j q) (+-zero i) (m .fst empty-word) tail
