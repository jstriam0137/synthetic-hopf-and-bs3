{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.PositiveOperationBarEndpoints where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; zero; suc; snotz; _+_)
open import Cubical.Data.Bool using (true; false; _and_; and-zeroʳ)
import Cubical.Data.FinData as F
import Cubical.Data.List as L
import Cubical.Data.Vec as V
open import Cubical.Relation.Nullary using (¬_)
import Cubical.Data.Empty as Empty
open import Cubical.Algebra.CommRing
import Cubical.Algebra.DirectSum.DirectSumHIT.Base as DS
import HopfInvariantOne.Algebra.MilnorConcatenation as Cat
import HopfInvariantOne.Algebra.MilnorFullCofaces as Full
import HopfInvariantOne.Algebra.MilnorWordTestSubstitution as Maps
import HopfInvariantOne.Algebra.ProjectiveChronologicalPaths as Path
import HopfInvariantOne.Algebra.ProjectiveWordInternalDegree as Deg
import HopfInvariantOne.Algebra.ProjectiveMilnorWordVariables as Vars
import HopfInvariantOne.Geometry.StableMilnorBarCupEvaluation as Separate
import HopfInvariantOne.Geometry.StableMilnorCobarWordFaces as Faces
import HopfInvariantOne.Geometry.StableMilnorOffDegree as Off
import HopfInvariantOne.Geometry.UniversalRawSquareObservation as Raw
import HopfInvariantOne.Algebra.AdmissibleWords as W

private
  read-unit : ∀ {p} (v : Vars.Grade p) → Vars.At.coeff p v .fst (CommRingStr.1r (Vars.R p .snd)) ≡ Path.Boolean.charges v (V.replicate 0)
  read-unit v with Path.Boolean.charges v (V.replicate 0)
  ... | false = refl
  ... | true = refl
  missing : ∀ {p} (v : Vars.Grade p) → ¬ (Deg.sum v ≡ 0) → Path.Boolean.charges v (V.replicate 0) ≡ false
  missing V.[] ne = Empty.rec (ne refl)
  missing (zero V.∷ v) ne = missing v ne
  missing (suc k V.∷ v) ne = refl
unit-zero : ∀ {p} (v : Vars.Grade p) → ¬ (Deg.sum v ≡ 0) → Vars.At.coeff p v .fst (CommRingStr.1r (Vars.R p .snd)) ≡ false
unit-zero v ne = read-unit v ∙ missing v ne
positive-word : ∀ (w : L.List ℕ) (d : ℕ) → W.degree w ≡ suc d → ¬ (Deg.sum (Raw.chron w) ≡ 0)
positive-word w d pos e = snotz (sym pos ∙ sym (Off.chron-degree w) ∙ e)

module At (p q : ℕ) where
  module E = Separate.At p q using (module S; module P; module Q; module T; module Left; module Right)
  open E
  module R = CommRingStr (Vars.R p .snd)
  module U = CommRingStr (Vars.R q .snd)

  module First (n : ℕ) (head : L.List (Vars.Grade (p + q))) (tail : Q.Blocks n) where
    blocks : T.Blocks (suc n)
    blocks F.zero = head
    blocks (F.suc i) = L.map S.right (tail i)
    private
      shift : ∀ i → T.pull F.zero blocks i ≡ L.map S.right (tail i)
      shift i = refl
      polynomial : ∀ x → T.Test.hom (T.pull F.zero blocks) .fst x ≡ S.Right.hom .fst (Q.Test.hom tail .fst x)
      polynomial = Maps.Agreement.agrees (T.Test.hom (T.pull F.zero blocks)) (S.Right.hom ∘cr Q.Test.hom tail)
        (λ c → cong (λ z → DS.base z c) (sym (S.zeros p q)))
        (λ { (i , h) → cong (λ w → T.W.wordValue w (suc h)) (shift i) ∙ sym (Right.word (tail i) (suc h)) })
    vanishes : (v : Vars.Grade p) (u : Vars.Grade q) → ¬ (Deg.sum v ≡ 0) → (x : Full.C n .fst) →
      T.Read.reader (v V.++ u) blocks .fst (Full.face n F.zero .fst x) ≡ false
    vanishes v u ne x = cong coeff (T.Coface.agrees F.zero blocks x ∙ polynomial x ∙ unit)
      ∙ S.pairing v u R.1r y ∙ cong (_and Vars.At.coeff q u .fst y) (unit-zero v ne)
      where
      y = Q.Test.hom tail .fst x
      coeff = Vars.At.coeff _ (v V.++ u) .fst
      unit : S.Right.hom .fst y ≡ (S.Left.hom .fst R.1r T.A.· S.Right.hom .fst y)
      unit = sym (T.A.·IdL _) ∙ cong (T.A._· S.Right.hom .fst y) (sym (IsCommRingHom.pres1 (S.Left.hom .snd)))

  module Last (n : ℕ) (blocks : T.Blocks (suc n)) (start : P.Blocks n)
    (prefix : ∀ j → blocks (F.weakenFin j) ≡ L.map S.left (start j)) where
    last = F.fromℕ (suc n)
    private
      shift : ∀ i → T.pull last blocks i ≡ L.map S.left (start i)
      shift i = cong (T.merge blocks) (Cat.last-placement n i) ∙ prefix i
      polynomial : ∀ x → T.Test.hom (T.pull last blocks) .fst x ≡ S.Left.hom .fst (P.Test.hom start .fst x)
      polynomial = Maps.Agreement.agrees (T.Test.hom (T.pull last blocks)) (S.Left.hom ∘cr P.Test.hom start)
        (λ c → cong (λ z → DS.base z c) (sym (S.zeros p q)))
        (λ { (i , h) → cong (λ w → T.W.wordValue w (suc h)) (shift i) ∙ sym (Left.word (start i) (suc h)) })
    vanishes : (v : Vars.Grade p) (u : Vars.Grade q) → ¬ (Deg.sum u ≡ 0) → (x : Full.C n .fst) →
      T.Read.reader (v V.++ u) blocks .fst (Full.face n last .fst x) ≡ false
    vanishes v u ne x = cong coeff (T.Coface.agrees last blocks x ∙ polynomial x ∙ unit)
      ∙ S.pairing v u y U.1r ∙ cong (Vars.At.coeff p v .fst y and_) (unit-zero u ne) ∙ and-zeroʳ _
      where
      y = P.Test.hom start .fst x
      coeff = Vars.At.coeff _ (v V.++ u) .fst
      unit : S.Left.hom .fst y ≡ (S.Left.hom .fst y T.A.· S.Right.hom .fst U.1r)
      unit = sym (T.A.·IdR _) ∙ cong (S.Left.hom .fst y T.A.·_) (sym (IsCommRingHom.pres1 (S.Right.hom .snd)))

  snoc : ∀ n → P.Blocks n → L.List (Vars.Grade (p + q)) → T.Blocks (suc n)
  snoc zero start end F.zero = end
  snoc (suc n) start end F.zero = L.map S.left (start F.zero)
  snoc (suc n) start end (F.suc j) = snoc n (λ i → start (F.suc i)) end j
  snoc-prefix : ∀ n start end (j : F.Fin n) → snoc n start end (F.weakenFin j) ≡ L.map S.left (start j)
  snoc-prefix (suc n) start end F.zero = refl
  snoc-prefix (suc n) start end (F.suc j) = snoc-prefix n (λ i → start (F.suc i)) end j

  module Final (n : ℕ) (start : P.Blocks n) (end : L.List (Vars.Grade (p + q))) =
    Last n (snoc n start end) start (snoc-prefix n start end)
