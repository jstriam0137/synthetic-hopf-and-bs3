{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SixthMooreClass where

-- An order-three fibre class survives after composing with α₁.
-- Its projection is zero by divisibility, hence it lifts through
-- the connecting map coming from S⁶ → fib(H₂).
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.HLevels using (isPropΠ)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'∘∙Hom; 1π')
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInKer)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import StablePrecomposition using (module StableRight)
open import ThreeByThree using (send; Period)
open import StemThree.TwoPrimaryReadout using (multiply)
open import TenthSuspensions using (A)
open import SevenRestriction using (encode; u)
import JamesCupLift
import SixthFibre
import FourteenthSixDescent as J
import SixthMooreInclusion
import MooreSixteen
import MooreSixteenThird as M
import SixthTripleDivision as Div
open IsGroupHom
open ST using (∣_∣₂)

private
  module Cup = JamesCupLift.At 4
  Y = S₊∙ 6
  eval : fst M.G → fst (A 6) → π' 19 Y
  eval a = ST.rec ST.squash₂ (λ z → fst (π'∘∙Hom 18 z) a)

  abstract
    linear : (a : fst M.G) (x : fst (A 6)) →
      eval a (pos 3 ℤ[ A 6 ]· x) ≡ pos 3 ℤ[ π'Gr 18 Y ]· eval a x
    linear = ST.elim (λ _ → isProp→isSet (isPropΠ (λ _ → ST.squash₂ _ _))) λ z x →
      flip {z} x ∙ homPresℤ· (StableRight.precompose 3 11 z Y) x (pos 3)
        ∙ cong (pos 3 ℤ[ π'Gr 18 Y ]·_) (sym (at {z} x))
      where
      at : {z : S₊∙ 19 →∙ S₊∙ 16} (x : fst (A 6)) →
        eval ∣ z ∣₂ x ≡ fst (StableRight.precompose 3 11 z Y) x
      at = ST.elim (λ _ → ST.isSetPathImplicit) (λ _ → refl)
      flip : {z : S₊∙ 19 →∙ S₊∙ 16} (x : fst (A 6)) →
        eval ∣ z ∣₂ (pos 3 ℤ[ A 6 ]· x) ≡ fst (StableRight.precompose 3 11 z Y) (pos 3 ℤ[ A 6 ]· x)
      flip {z} x = at {z} (pos 3 ℤ[ A 6 ]· x)

    annihilates : (x : fst (A 6)) → Period 3 (π'Gr 18 Y) (eval M.α x)
    annihilates = ST.elim (λ _ → ST.isSetPathImplicit) λ z →
      send {n = 3} (π'∘∙Hom 18 z) M.α (sym (multiply M.G M.U.generator 3 8) ∙ M.U.period _)

    vanishes : (x : fst (A 6)) → Period 3 (A 6) x → eval M.α x ≡ 1π' 19
    vanishes x p = T.rec (ST.squash₂ _ _)
      (λ { (v , t) → cong (eval M.α) (sym t) ∙ linear M.α v ∙ annihilates v }) (Div.sixth x p)

module At (h : Cup.James) (p : Cup.Agreement encode u h) where
  open SixthFibre.On h p using (module G)
  private
    module R = SixthMooreInclusion.At h p
    module D = J.At h p
  private
    abstract
      dies : (v : S₊∙ 16 →∙ G.fib) → isInKer (G.fib→A 18) (fst (π'∘∙Hom 18 v) M.α)
      dies v = assoc M.α ∙ vanishes (fst (G.fib→A 15) ∣ v ∣₂)
        (send {n = 3} (G.fib→A 15) ∣ v ∣₂ (R.three ∣ v ∣₂))
        where
        assoc : (a : fst M.G) → fst (G.fib→A 18) (fst (π'∘∙Hom 18 v) a) ≡ eval a (fst (G.fib→A 15) ∣ v ∣₂)
        assoc = ST.elim (λ _ → ST.isSetPathImplicit) λ z → cong ∣_∣₂ (sym (∘∙-assoc (fst , refl) v z))
  abstract
    witness : T.∥ Σ[ x ∈ fst D.Middle ] (¬ isInKer D.out x) ∥₁
    witness = T.rec T.squash₁ (λ { (i , c) →
      let v = i ∘∙ MooreSixteen.C.j in
      T.map (λ { (x , q) → x , λ e → M.detects i c (sym q ∙ e) })
        (G.Ker-fib→A⊂Im-B→fib 18 _ (dies v)) }) R.comparison
