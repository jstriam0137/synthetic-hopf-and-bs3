{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module NineteenEtaCoordinates where

-- Between successive Postnikov sections the entire action of η
-- depends only on the short coordinate in degree eighteen.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (retEq)
open import Cubical.Data.Nat.Base using (ℕ; suc)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupEquiv)
open import Cubical.Algebra.Group.MorphismProperties using (GroupEquiv→GroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import HigherBinary using (module Stem18)
open import HigherSections using (module Section18)
open import EighteenBinary using (e; h)
open import DyadicPowers using (dyadic; natural)
open import SpectrumCharts using (G)
import EighteenIntegral as E
import EighteenMarked as M
import NineteenEtaAction as Action
import NineteenSection as Previous
import NineteenCoordinates as N
import NineteenOddFactors as Odd
open IsGroupHom

times-η : fst E.Model → fst N.Model
times-η x = pos (fst (snd x)) ℤ[ N.Model ]· dyadic N.Model 2 N.a

module At (k : ℕ) where
  module Q = Section18 (suc k)
  open Previous.At k public using (product; ξ)
  read = fst (fst (E.section (suc k)))
  X = G 19 k
  private module L = GroupStr (snd Stem18.L)

  abstract
    binary : (x : fst E.Model) → fst Q.binary (read x) ≡ fst (fst M.chart) x
    binary x = cong fst (retEq (fst Q.chart) (fst (fst M.chart) x , L.1g))

    coefficient : (x : fst E.Model) →
      Action.Axes.j (fst Q.binary (read x)) ≡ fst (snd x)
    coefficient x = cong Action.Axes.j (binary x)
      ∙ cong (λ z → fst (snd z)) (retEq (fst M.chart) x)

    evaluate : (x : fst E.Model) → fst product (read x) ≡
      pos (fst (snd x)) ℤ[ X ]· dyadic X 2 ξ
    evaluate x = Action.At.action k (read x)
      ∙ cong (λ j → pos j ℤ[ X ]· dyadic X 2 ξ) (coefficient x)

    long : fst product (read e) ≡ GroupStr.1g (snd X)
    long = evaluate e

    short : fst product (read h) ≡ dyadic X 2 ξ
    short = evaluate h ∙ GroupStr.·IdR (snd X) _

  module Given (chart : GroupEquiv N.Model X) (first : fst (fst chart) N.a ≡ ξ) where
    private f = GroupEquiv→GroupHom chart

    abstract
      formula : (x : fst E.Model) → fst product (read x) ≡ fst (fst chart) (times-η x)
      formula x = evaluate x
        ∙ cong (pos (fst (snd x)) ℤ[ X ]·_) (cong (dyadic X 2) (sym first)
            ∙ sym (natural f 2 N.a))
        ∙ sym (homPresℤ· f (dyadic N.Model 2 N.a) (pos (fst (snd x))))
