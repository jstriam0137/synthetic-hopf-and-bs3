{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ThirdCubicLifting where

-- The term π₉(S³) of order three forces the cubic James map
-- to hit all 3-torsion in π₁₀(S⁷). The same holds for
-- precomposition by every suspension.
open import Cubical.Foundations.Prelude hiding (lower)
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (invEq; retEq)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Nat.Base using (ℕ; suc)
open import Cubical.Data.Nat.Properties using (snotz)
open import Cubical.Data.Unit using (tt)
open import Cubical.Relation.Nullary using (¬_)
import Cubical.Data.Empty as Empty
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as S
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'∘∙Hom; π'-comm; 1π')
open import Cubical.Homotopy.Group.LES using (module π'LES)
open import Cubical.Homotopy.Group.SuspensionMap using (suspMap)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties using (compGroupEquiv; invGroupIso; GroupIso→GroupEquiv)
open import StemSeven.TorsionTransfer using (inverse)
open import StemSeven.Cyclic120 using (module Chart)
open import ThreeByThree using (send; Period; Reflects)
open import ChosenCharts using (C)
open import PrimeTransfer using (module Powers)
open import PrimaryHeight using (cancel)
open import PeriodCharts using (times)
open import ThirdCubicInvariant using (James)
open import ThirdCubicBridge using (Bridge; Extended)
import TorsionLifts as D
import PrimaryCompare as Compare
import TernaryLine
import LoopHopf
open IsGroupHom

module L = LoopHopf.Between (S₊∙ 2) (S₊∙ 6)
module A = L.Source
module B = L.Target
V = Ω (S₊∙ 3)
W = Ω (S₊∙ 7)
P = π'Gr 7 (S₊∙ 5)
R = π'Gr 9 (S₊∙ 7)

module At (c₅ : GroupEquiv (C 24) P) (c₉ : GroupEquiv (C 2) (π'Gr 8 (S₊∙ 5)))
    (d₃ : GroupEquiv (C 3) (π'Gr 8 (S₊∙ 3))) (d₇ : GroupEquiv (C 2) (π'Gr 8 (S₊∙ 7)))
    (d₁₀ : GroupEquiv (C 24) R)
    (u : fst P) (t : Period 3 P u) (nz : ¬ (u ≡ 1π' 8))
    (h : James) (e : Extended h) where
  module K = π'LES h
  private
    open Extended e using (basic; reflect-q)
    open Bridge basic using (q; k; X; to-sphere; to-fibre)
    q₈ = π'∘∙Hom 7 q
    k₈ = π'∘∙Hom 7 k
    f = K.fib→A 7
    d = K.B→fib 7
    G = π'Gr 7 V
    E = π'Gr 7 W
    chart = compGroupEquiv d₃ (GroupIso→GroupEquiv (invGroupIso (A.adj 7)))
    x = fst (fst chart) (1 , tt)
    c = π'-comm 6 {A = K.fib}
    c' = π'-comm 6 {A = S₊∙ 5}
    module U = Compare.Through 3 (π'-comm 6 {A = X}) c' c q₈ k₈ (to-sphere 4)
      (to-fibre 4 8 refl) (reflect-q 4 (times {π'Gr 8 (S₊∙ 5)} 3 2 (Chart.period 1 _ c₉)))
      (Compare.reduce {P} 3 8 (inverse 3 8 2 5 refl) (Chart.period 23 _ c₅))
    module Q = TernaryLine.At P c'
    module M = TernaryLine.At.Read (π'Gr 7 K.fib) c f
      (compGroupEquiv (Q.From.chart 23 8 refl c₅ u t nz) U.chart)
    module H = D.Bound d f (K.Ker-fib→A⊂Im-B→fib 7) 3 3 8 (inverse 3 8 2 5 refl)
      (Chart.period 23 _ (compGroupEquiv d₁₀ (GroupIso→GroupEquiv (invGroupIso (B.adj 8)))))

    abstract
      nonzero : ¬ (x ≡ 1π' 8)
      nonzero r = snotz (cong fst (sym (retEq (fst chart) (1 , tt))
        ∙ cong (invEq (fst chart)) (r ∙ sym (pres1 (snd chart))) ∙ retEq (fst chart) (0 , tt)))

      lower : isInIm f x
      lower = K.Ker-A→B⊂Im-fib→A 7 x (cancel {E} 3 2 (inverse 3 2 2 1 refl) _
        (send {n = 3} (K.A→B 7) x (Chart.period 2 G chart x))
        (Chart.period 1 E (compGroupEquiv d₇ (GroupIso→GroupEquiv (invGroupIso (B.adj 7)))) _))

      reflects : Reflects 3 f
      reflects z p r = T.rec (S.squash₂ _ _) (λ { (v , a , b) →
        M.reflects v (Powers.reduce 3 (π'Gr 7 K.fib) U.reduced 2 v a)
          (λ s → nonzero (sym b ∙ s)) z p r }) (H.raise x (Chart.period 2 G chart x) lower)

  abstract
    lift-three : (w : fst R) → Period 3 R w → isInIm (L.H h 8) w
    lift-three w a = T.map (λ { (y , r) → fst (A.up 8) y ,
      cong (fst (B.up 8)) (cong (fst (K.A→B 8)) (Iso.ret (fst (A.adj 8)) y) ∙ r)
        ∙ Iso.sec (fst (B.adj 8)) w })
      (K.Ker-B→fib⊂Im-A→B 7 (fst (B.down 8) w) (reflects _
        (send {n = 3} d _ (send {n = 3} (B.down 8) w a))
        (K.Im-B→fib⊂Ker-fib→A 7 _ T.∣ fst (B.down 8) w , refl ∣₁)))

    pre : (m : ℕ) (g : S₊∙ (suc m) →∙ S₊∙ 9) (w : fst R) → Period 3 R w →
      isInIm (L.H h m) (S.map (_∘∙ suspMap m g) w)
    pre m g w a = T.map (λ { (v , r) → S.map (_∘∙ suspMap m g) v ,
      L.Right.natural m 8 g h v ∙ cong (S.map (_∘∙ suspMap m g)) r }) (lift-three w a)
