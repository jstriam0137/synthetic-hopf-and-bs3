{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module TwentyBinaryChart where

-- The two-primary twentieth stem is cyclic of order eight.
-- Its unique involution is the already marked product κν².
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (invEq; secEq)
open import Cubical.Data.Sigma using (Σ≡Prop)
open import Cubical.Relation.Nullary using (¬_)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupEquiv)
open import Cubical.Algebra.Group.MorphismProperties using (GroupEquiv→GroupHom)
open import DyadicPowers using (module Op)
open import DivisibleKernel using (Divides; module Split)
open import DyadicPowers using (dyadic; natural)
open import StableTower
open import KappaNuSquare using (X; κν²; period; nonzero)
open import TwentyBinary using (K; L; twice; bound; eight)
import TwentySurvival
import DyadicCyclicChart
open IsGroupHom

module M = DyadicCyclicChart.Along 2 6 refl
module P = TwentyBinary.Sphere 24
w = fst P.binary κν²
Chart = Σ[ e ∈ GroupEquiv M.C K ] fst (fst e) M.middle ≡ w

private
  module D = Split K L X P.chart using (divides)
  abstract
    divides : Divides P.binary
    divides = D.divides λ x → T.∣ invEq (fst twice) x ,
      Σ≡Prop (λ _ → T.squash₁) (cong fst (secEq (fst twice) x)) ∣₁

    order : Op.twice K w ≡ Op.1g K
    order = sym (pres· (snd P.binary) κν² κν²) ∙ cong (fst P.binary) period ∙ pres1 (snd P.binary)

    read : fst P.put w ≡ κν²
    read = P.read κν² T.∣ 1 , period ∣₁

    live : ¬ (w ≡ Op.1g K)
    live e = nonzero (sym read ∙ cong (fst P.put) e ∙ pres1 (snd P.put))

    witness : T.∥ Σ[ x ∈ fst K ] ¬ (dyadic K 2 x ≡ Op.1g K) ∥₁
    witness = T.rec T.squash₁ (TwentySurvival.For.survives {G = K} P.binary divides) exists₁₂

  module At (x : fst K) (h : ¬ (dyadic K 2 x ≡ Op.1g K)) where
    module A = M.Given {G = K} bound x (eight x) h using (chart; unique)
    mark : Chart
    mark = A.chart , A.unique w order live

abstract
  marked : T.∥ Chart ∥₁
  marked = T.map (λ { (x , h) → At.mark x h }) witness

  chart : T.∥ GroupEquiv M.C K ∥₁
  chart = T.map fst marked

  fourth : (e : Chart) → dyadic X 2 (fst P.put (fst (fst (fst e)) M.one)) ≡ κν²
  fourth e = sym (natural P.put 2 _) ∙ cong (fst P.put)
    (sym (natural (GroupEquiv→GroupHom (fst e)) 2 M.one) ∙ snd e) ∙ read
