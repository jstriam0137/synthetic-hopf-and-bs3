{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ThirdSquareVanish where

-- The odd cross term through S⁹ vanishes integrally.
-- Every period-three class in π₁₆(S⁶) is a triple, and its root
-- desuspends to S⁵. This lets us move that triple to π₆(S³).
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (invEq; secEq)
open import Cubical.Foundations.HLevels using (isPropΠ)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Nat.Base using (ℕ)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'∘∙Hom; π'-comm; 1π')
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupHom; isInIm; isInKer)
open import Cubical.Algebra.Group.MorphismProperties using (GroupEquiv→GroupHom; invGroupEquiv)
open import Cubical.Algebra.Group.Subgroup using (kerGroup≡)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import StemSeven.Cyclic120 using (module Chart)
open import StemSeven.TorsionTransfer using (module Torsion)
open import StemThree.FiniteFamilyBound using (Bound)
open import StemThree.TwoPrimaryReadout using (multiply)
open import TenthCharts using (five-six)
open import TenthSuspensions using (A)
open import TenthDescent using (E₅)
open import ThreeByThree using (send; Period)
open import UnstableClient using (nine-three)
open import BetaOne using (α₁)
import HopfKernel.Brunerie as Whitehead
import StemSeven.EtaPre as Pre
import StemSeven.ThirdChart as Third
import BetaFive as Five
import BetaTriple
import TenthComplete as Ten
import NinthTorsion as N
import ThirdSquare as Mark
open ST using (∣_∣₂)
open IsGroupHom

G = π'Gr 5 (S₊∙ 3)
H = π'Gr 15 (S₊∙ 3)
V = π'Gr 8 (S₊∙ 3)
W = π'Gr 15 (S₊∙ 9)

private
  back = GroupEquiv→GroupHom (invGroupEquiv five-six)
  module C = Chart 2 V nine-three
  module Three = Torsion V (π'-comm 7 {A = S₊∙ 3}) 3
  module Critical = Whitehead.Critical 6

  abstract
    divides : (c : Five.Candidate) (x : fst (A 5)) → Period 3 (A 5) x →
      Σ[ v ∈ fst (A 5) ] pos 3 ℤ[ A 5 ]· v ≡ x
    divides (v , m) x z = fst (fst r) , sym (homPresℤ· N.forget (fst r) (pos 3)) ∙ cong fst (snd r)
      where
      module Cyclic = Chart 8 N.B (Ten.Lower.At.chart v m)
      u : fst N.B
      u = x , multiply (A 5) x 3 3 ∙ cong (pos 3 ℤ[ A 5 ]·_) z ∙ rUnitℤ· (A 5) (pos 3)
      r : Σ[ t ∈ fst N.B ] pos 3 ℤ[ N.B ]· t ≡ u
      r = Cyclic.divide 2 3 refl u (kerGroup≡ N.Nine.scale (homPresℤ· N.forget u (pos 3) ∙ z))

    small : Bound 3 (fst Three.group)
    small l u = T.map (λ { (c , p) → c , λ i j r → kerGroup≡ Three.scale (p i j r) })
      (C.bound l (λ i → fst (u i)))

    multiple : (m : Mark.Good) (y : fst V) →
      Σ[ n ∈ ℕ ] pos n ℤ[ V ]· ∣ Mark.Good.a m ∘∙ α₁ 1 ∣₂ ≡ y
    multiple m y = fst (invEq chart (y , C.period y)) , cong fst (secEq chart (y , C.period y))
      where
      a : fst V
      a = ∣ Mark.Good.a m ∘∙ α₁ 1 ∣₂
      module P = Third.On.Inside V a (C.period a) (Mark.Good.nonzero m) Three.scale (C.period a)
      open import Cubical.Foundations.Equiv using (_≃_)
      open import Cubical.Data.Fin.Base using (Fin)
      chart : Fin 3 ≃ fst Three.group
      chart = fst (P.chart small)

module On (a : S₊∙ 6 →∙ S₊∙ 3) (three : Period 3 G ∣ a ∣₂) where
  post = π'∘∙Hom 15 a
  private
    abstract
      suspended : (x : fst (A 5)) → Period 3 H (fst post (fst E₅ x))
      suspended = ST.elim (λ _ → ST.isSetPathImplicit) λ u →
        send {n = 3} (Pre.With.At.by u (S₊∙ 3)) ∣ a ∣₂ three

  abstract
    vanishes : (x : fst (A 6)) → Period 3 (A 6) x → isInKer post x
    vanishes x p = T.rec (ST.squash₂ _ _) (λ c →
      let v , q = divides c (fst back x) (send {n = 3} back x p)
      in cong (fst post) (sym (secEq (fst five-six) x) ∙ cong (fst E₅) (sym q)
        ∙ homPresℤ· E₅ v (pos 3)) ∙ homPresℤ· post _ (pos 3) ∙ suspended v) Five.exists

    square : (x : fst W) → isInKer (π'∘∙Hom 15 (a ∘∙ α₁ 1)) x
    square = ST.elim (λ _ → ST.isSetPathImplicit) λ u →
      cong ∣_∣₂ (∘∙-assoc a (α₁ 1) u)
        ∙ vanishes (fst BetaTriple.post ∣ u ∣₂) (BetaTriple.post-three ∣ u ∣₂)

abstract
  suspended-zero : (u : S₊∙ 15 →∙ S₊∙ 8) (v : fst V) →
    isInKer (Pre.With.At.by u (S₊∙ 3)) v
  suspended-zero u v = T.rec (ST.squash₂ _ _) (λ m →
    let k , e = multiple m v
        f = Pre.With.At.by u (S₊∙ 3)
    in cong (fst f) (sym e) ∙ homPresℤ· f _ (pos k)
      ∙ cong (pos k ℤ[ H ]·_) (On.square (Mark.Good.a m) (Mark.Good.three m) (fst Critical.E ∣ u ∣₂))
      ∙ rUnitℤ· H (pos k)) Mark.exists

  zero : (f : S₊∙ 9 →∙ S₊∙ 3) (x : fst W) → isInKer (π'∘∙Hom 15 f) x
  zero f x = T.rec (ST.squash₂ _ _) (λ { (y , p) →
    cong (fst (π'∘∙Hom 15 f)) (sym p) ∙ test y }) (Critical.suspension-onto x)
    where
    test : (y : π' 15 (S₊∙ 8)) → isInKer (π'∘∙Hom 15 f) (fst Critical.E y)
    test = ST.elim (λ _ → ST.isSetPathImplicit) λ u → suspended-zero u ∣ f ∣₂
