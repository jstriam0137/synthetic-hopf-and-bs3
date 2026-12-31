{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module EtaStarSixteen where

-- The Toda construction begins on S¹⁶. On S¹⁵ the same two σ
-- factors multiply to the attaching class. Consequently the first
-- James invariant of the constructed representative is exactly η.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Sum as Sum using ()
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Relation.Nullary using (¬_)
import Cubical.Data.Empty as Empty
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.HITs.Susp using (suspFun∙)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'∘∙Hom; 1π')
open import Cubical.Homotopy.Group.SuspensionMap using (suspMapπ'Hom; botᵣ)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open import Cubical.Algebra.Group.ZAction using (homPresℤ·)
open import StableStems.SeventhRange using () renaming (projection to σ)
open import StableStems.ClassicalLow using (first; first-at-one)
open import LowProducts using (η)
open import StemSeven.Cyclic120 using (module Chart)
open import HigherStems.ScalarComposition using (degree; source-degree; target-degree)
open import SuspendedClasses using (normalize)
open import WhiteheadReadout using (module TwoCases)
open import FifteenSquareMark using (Live; twice-square)
open import EtaStageBoundary using (module M; module J; j; read; w)
import FifteenSigmaDouble
import EtaStageBoundary as Stage
import HigherStems.Toda as Toda
import HigherStems.TodaNaturality as Natural
import TodaAdjunction
open IsGroupHom
open ST using (∣_∣₂)

module Star = Toda.Bracket (σ 7) (σ 14 ∘∙ degree 29 2) (η 27)
H = J.H
Output = Σ[ x ∈ fst J.Y ] Star.Member x × (fst H x ≡ ∣ η 26 ∣₂)

private
  module A = GroupStr (snd J.Y)
  module B = GroupStr (snd J.Z)
  module C = TwoCases (first 26) using (cases)
  f = σ 6
  g = σ 13 ∘∙ degree 28 2
  h = η 26
  module P = Natural.Post M.read (j ∘∙ f) g h using (member)
  module Adj = TodaAdjunction.On {a = 29} {b = 28} {c = 21} (S₊∙ 15)
    (M.read ∘∙ (j ∘∙ f)) g h (σ 7) (σ 14 ∘∙ degree 29 2) (η 27) using (send)

  abstract
    right : ∣ g ∘∙ h ∣₂ ≡ 1π' 30
    right = cong ∣_∣₂ (∘∙-assoc (σ 13) (degree 28 2) h)
      ∙ cong (fst (π'∘∙Hom 29 (σ 13))) (target-degree (η 25) 2
        ∙ Chart.period 1 _ (first 26) ∣ h ∣₂) ∙ pres1 (snd (π'∘∙Hom 29 (σ 13)))

    left : Live → ∣ f ∘∙ g ∣₂ ≡ ∣ w ∣₂
    left live = cong ∣_∣₂ (sym (∘∙-assoc f (σ 13) (degree 28 2)))
      ∙ source-degree 28 2 (f ∘∙ σ 13) ∙ FifteenSigmaDouble.Given.product live

    bottom : ∣ botᵣ {A = S₊∙ 15} 22 (M.read ∘∙ (j ∘∙ f)) ∣₂ ≡ ∣ σ 7 ∣₂
    bottom = M.InDegree.realize-bottom 21 ∣ f ∣₂

    middle : ∣ suspFun∙ (fst g) ∣₂ ≡ ∣ σ 14 ∘∙ degree 29 2 ∣₂
    middle = cong ∣_∣₂ (normalize 28 g) ∙ cong (fst s) (source-degree 28 2 (σ 13))
      ∙ homPresℤ· s ∣ σ 13 ∣₂ (pos 2) ∙ sym (source-degree 29 2 (σ 14))
      where
      s : GroupHom (π'Gr 28 (S₊∙ 22)) (π'Gr 29 (S₊∙ 23))
      s = suspMapπ'Hom {A = S₊∙ 22} 28

    last : ∣ suspFun∙ (fst h) ∣₂ ≡ ∣ η 27 ∣₂
    last = cong ∣_∣₂ (normalize 29 h)

    positive : (y : fst J.Y) → ¬ isInKer H y → fst H (A.inv y) ≡ ∣ η 26 ∣₂
    positive y n = Sum.rec (λ p → Empty.rec (n (sym (GroupTheory.invInv J.Z _)
      ∙ cong B.inv (sym (presinv (snd H) y) ∙ p) ∙ GroupTheory.inv1g J.Z)))
      (λ p → p ∙ first-at-one 26) (C.cases (fst H (A.inv y)))

module At (live : Live) where
  private
    module Pair = Stage.At.Pair twice-square live f g (left live) using (module B; detects-H; exists)

  -- Transport a specified stage member while retaining the James reading.
  abstract
    produce : Pair.B.Candidate → Output
    produce (x , m) = A.inv (fst read x) ,
      Adj.send bottom middle last (fst (π'∘∙Hom 30 M.read) x) (P.member x m) ,
      positive (fst read x) (Pair.detects-H x m)

    exists : T.∥ Output ∥₁
    exists = T.map produce (Pair.exists right)
