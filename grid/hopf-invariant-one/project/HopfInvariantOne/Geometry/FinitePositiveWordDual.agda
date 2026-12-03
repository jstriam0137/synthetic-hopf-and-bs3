{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.FinitePositiveWordDual where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (invEq; retEq; secEq)
open import Cubical.Foundations.Isomorphism using (iso; isoToEquiv)
open import Cubical.Foundations.HLevels using (isOfHLevelPath)
open import Cubical.Data.Nat using (ℕ; suc; _+_; +-zero; inj-m+)
open import Cubical.Data.Nat.Order using (_≤_; _<_; ≤-trans; ≤SumLeft; ¬-<-zero)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Fin.Base using (Fin)
open import Cubical.Data.List.Base using ([]; _∷_)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Subgroup using (kerGroup; kerGroup≡)
open import Cubical.Algebra.Group.MorphismProperties using (makeIsGroupHom; GroupHom≡; compGroupHom; compGroupEquiv; GroupEquiv→GroupHom)
open import Cubical.Algebra.AbGroup.Instances.Hom using (HomAbGroup)
open import Cubical.Algebra.AbGroup.Instances.Pi using (ΠAbGroup)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM∙)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRed; coHomRedGr; coHomFun∙)
import Cubical.HITs.SetTruncation as ST
open import HopfInvariantOne.Geometry.FiniteEMTower using (EMCoordinates)
open import HopfInvariantOne.Geometry.CupSuspensionEquivalence using (reduced-degree-map)
import HopfInvariantOne.Algebra.AdmissibleWords as W
import HopfInvariantOne.Algebra.FiniteBooleanWordBasis as Basis
import HopfInvariantOne.Geometry.SteenrodExpressionEvaluation as Exp
import HopfInvariantOne.Geometry.GeometricLayerWordCoordinates as Raw
import HopfInvariantOne.Geometry.StableOperationWordAction as Action
import HopfInvariantOne.Geometry.ShiftedStableAdmissibleBasis as Word
import HopfInvariantOne.Geometry.FullRelativeLayerEvaluation as Full
import HopfInvariantOne.Geometry.RelativeOperationDual as Rel
import HopfInvariantOne.Geometry.FiniteIntrinsicAdamsPage as Rows
import HopfInvariantOne.Geometry.FiniteAdamsStages as Stages

private
  cast : {X : Pointed₀} {d N : ℕ} (p : d ≡ N) (x : coHomRed d ℤ/2 X) →
    subst (λ s → coHomRed s ℤ/2 X) p x ≡ reduced-degree-map p x
  cast {X} {d} p x = J (λ N p → subst (λ s → coHomRed s ℤ/2 X) p x ≡ reduced-degree-map p x)
    (substRefl x ∙ sym (Exp.DegreeTransport.degree-refl x)) p
  empty-axis : {X : Pointed₀} (d N : ℕ) (f : X →∙ EM∙ ℤ/2 d) (eq : d + 0 ≡ N) →
    coHomFun∙ N f (Word.Shift.word d N ([] , tt , eq)) ≡ reduced-degree-map (sym (+-zero d) ∙ eq) ST.∣ f ∣₂
  empty-axis d N f eq = Action.Pull.cast f p (Word.Shift.u d N) ∙ cast p (coHomFun∙ d f (Word.Shift.u d N))
    ∙ cong (reduced-degree-map p) (cong ST.∣_∣₂ (∘∙-idʳ f))
    where p = sym (+-zero d) ∙ eq

module Window (base w : ℕ) (room : w ≤ base) where
  private module T = Stages.Window base w room using (Layer)
  module Row {h : ℕ} {X : Pointed₀} (layer : T.Layer h X) (n t : ℕ) (inside : t ≤ w) where
    private module L = T.Layer layer using (L; a; obs; k; weak; minimum; simple; stable; upper)
    open EMCoordinates L.L using (count; degree)
    module In (grade : 3 + n ≡ L.a + t) where
      private
        N = 3 + n
        module F = Full.Layer L.obs n using (Q; π; evaluate; module F; reads; module Complete)
        module R = Rel.At L.obs n using (module G; module C; coordinates)
        module O = Raw.At L.obs (suc L.k) (suc L.k) (suc L.k) L.weak L.minimum L.minimum L.simple L.minimum using (module In; module G)
        module I = O.In N (subst (_< L.a + L.a) (sym grade) (L.stable t inside))
          (subst (_≤ suc L.k + suc L.k) (sym grade) (L.upper t inside)) using (module B; actual; read; selected; elsewhere)
        H = coHomRedGr N ℤ/2 F.Q
        Dual = HomAbGroup H ℤ/2
        module V = Basis.At.To H I.B.Label I.B.finite I.read I.actual I.selected I.elsewhere ℤ/2 using (agree)
        module G = Full.Forms F.Q N using (G; equal)
      -- Each test consists of one already enumerated geometric word axis.
      Index = Σ I.B.Label (λ i → ¬ (degree (i .fst) ≡ N))
      tests : AbGroupHom Dual (ΠAbGroup {X = Index} λ _ → ℤ/2)
      tests .fst f (i , _) = f .fst (I.actual i)
      tests .snd = makeIsGroupHom λ _ _ → refl
      forms = Group→AbGroup (kerGroup tests) (λ x y → kerGroup≡ tests (AbGroupStr.+Comm (Dual .snd) (x .fst) (y .fst)))
      private
        kills : (f : G.G .fst) (j : Fin count) (ne : ¬ (degree j ≡ N)) (u : coHomRed N ℤ/2 (EM∙ ℤ/2 (degree j))) →
          f .fst .fst (coHomFun∙ N (O.G.P.projection j) u) ≡ AbGroupStr.0g (ℤ/2 .snd)
        kills f j ne = ST.elim (λ _ → isOfHLevelPath 2 (AbGroupStr.is-set (ℤ/2 .snd)) _ _)
          λ op → funExt⁻ (f .snd) (degree j , ne , op , ST.∣ O.G.P.projection j ∣₂)
      restrict : AbGroupHom G.G forms
      restrict .fst f .fst = f .fst
      restrict .fst f .snd = funExt (λ { ((j , v) , ne) → kills f j ne (Word.Shift.word (degree j) N v) })
      restrict .snd = makeIsGroupHom λ _ _ → kerGroup≡ tests (GroupHom≡ refl)
      private
        vals : (f : forms .fst) (j : Fin count) → degree j ≡ N → ℤ/2 .fst
        vals f j p = f .fst .fst (reduced-degree-map p (R.C.generators j))
        back : forms .fst → G.G .fst
        back f = F.evaluate .fst (invEq (R.coordinates .fst) (vals f))
        covers : (f : forms .fst) → restrict .fst (back f) ≡ f
        covers f = kerGroup≡ tests (GroupHom≡ (funExt (V.agree (back f .fst) (f .fst) on)))
          where
          y = invEq (R.coordinates .fst) (vals f)
          on : (i : I.B.Label) → back f .fst .fst (I.actual i) ≡ f .fst .fst (I.actual i)
          on (j , [] , adm , eq) = cong (back f .fst .fst) z
            ∙ cong (λ u → u j p) (F.reads y ∙ secEq (R.coordinates .fst) (vals f))
            ∙ sym (cong (f .fst .fst) z)
            where
            p = sym (+-zero (degree j)) ∙ eq
            z = empty-axis (degree j) N (O.G.P.projection j) eq
          on i@(j , (a ∷ v) , adm , eq) = funExt⁻ (restrict .fst (back f) .snd) (i , off)
            ∙ sym (funExt⁻ (f .snd) (i , off))
            where
            pos : 0 < a + W.degree v
            pos = ≤-trans (adm .fst) ≤SumLeft
            off : ¬ (degree j ≡ N)
            off p = ¬-<-zero (subst (0 <_) (inj-m+ {m = degree j} (eq ∙ sym p ∙ sym (+-zero (degree j)))) pos)
      chart : AbGroupEquiv G.G forms
      chart .fst = isoToEquiv (iso (restrict .fst) back covers (λ f → G.equal (back (restrict .fst f)) f
        (λ x → cong (λ z → z .fst .fst x) (covers (restrict .fst f)))))
      chart .snd = restrict .snd
      private module E = F.Complete (Rows.Window.Single.complete base w room layer n t inside grade)
      relative : AbGroupEquiv F.π forms
      relative = compGroupEquiv E.chart chart
