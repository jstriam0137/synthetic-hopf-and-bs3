{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module SixteenCharts where

-- Read a common marked chart on any copy of the stable group.
-- The result retains both the Toda representative detected by η
-- and the seventh-filtration representative.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (invEq; secEq)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Sigma using (_×_; ≡-×)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupEquiv)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupEquiv; invGroupEquiv)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤ/2-elim; ℤGroup/_)
open import DyadicPowers using (module Op)
open import FiniteBinaryExtensions using (Two)
open import EighthClassification using (Klein)
open import EtaStarStable using (X)
open import SixteenBinary using (Mark; Late; Marked; Separated₁₆; marked)
open import EtaStarPeriod using (twice)
open IsGroupHom

i j : fst Klein
i = (1 , tt) , (0 , tt)
j = (0 , tt) , (1 , tt)

module Read {Y : Group₀} (e : GroupEquiv Y X) where
  Chart = Σ[ a ∈ GroupEquiv Klein Y ] Mark (fst (fst e) (fst (fst a) i)) ×
    Late (fst (fst e) (fst (fst a) j))
  abstract
    move : Marked → Chart
    move (a , p , q) = compGroupEquiv a (invGroupEquiv e) ,
      subst Mark (sym (secEq (fst e) (fst (fst a) i))) p ,
      subst Late (sym (secEq (fst e) (fst (fst a) j))) q

    read : Separated₁₆ → T.∥ Chart ∥₁
    read h = T.map move (marked h twice)

    chart : Separated₁₆ → T.∥ GroupEquiv Klein Y ∥₁
    chart h = T.map fst (read h)

    exponent : Separated₁₆ → Two Y
    exponent h x = T.rec (Op.is-set Y _ _) (λ a → by-chart a) (chart h)
      where
      module F = GroupStr (snd (ℤGroup/ 2))
      bit : Two (ℤGroup/ 2)
      bit = ℤ/2-elim {A = λ u → (u F.· u) ≡ F.1g} refl refl
      small : Two Klein
      small (u , v) = ≡-× (bit u) (bit v)
      by-chart : GroupEquiv Klein Y → Op.twice Y x ≡ Op.1g Y
      by-chart a = let y = invEq (fst a) x in sym (cong (Op.twice Y) (secEq (fst a) x))
        ∙ sym (pres· (snd a) y y) ∙ cong (fst (fst a)) (small y) ∙ pres1 (snd a)
