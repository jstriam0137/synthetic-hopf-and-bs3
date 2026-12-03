{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.GeometricBarFormPullback where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (secEq)
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_; +-zero; +-comm)
open import Cubical.Data.Nat.Order using (_≤_; ¬-<-zero)
open import Cubical.Data.List.Base using ([]; _∷_)
open import Cubical.Data.Fin.Base using (Fin)
open import Cubical.Relation.Nullary using (¬_)
import Cubical.Data.Empty as Empty
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom; GroupHom≡; makeIsGroupHom; GroupEquiv→GroupHom; invGroupEquiv)
open import Cubical.Algebra.Group.Subgroup using (kerGroup; kerGroup≡)
open import Cubical.Algebra.AbGroup.Instances.Hom using (HomAbGroup)
open import Cubical.Algebra.AbGroup.Instances.Pi using (ΠAbGroup)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRedGr; coHomFun∙)
open import HopfInvariantOne.Geometry.FiniteEMTower using (EMCoordinates)
import HopfInvariantOne.Algebra.AdmissibleWords as Word
import HopfInvariantOne.Algebra.AdemRewriting as A
import HopfInvariantOne.Algebra.FreeLeadingBarForms as Forms
import HopfInvariantOne.Geometry.GradedStableMilnorBarCochains as G
import HopfInvariantOne.Geometry.ActualOperationFreeBar as Bar
import HopfInvariantOne.Geometry.FiniteFreeLayerBarExtension as Ext
import HopfInvariantOne.Geometry.FreeBarPositiveOperationChain as P
import HopfInvariantOne.Geometry.GeometricLayerWordCoordinates as Raw
import HopfInvariantOne.Geometry.FinitePositiveWordDual as Test
import HopfInvariantOne.Geometry.FullRelativeLayerEvaluation as Full
import HopfInvariantOne.Geometry.ShiftedStableAdmissibleBasis as Slot
import HopfInvariantOne.Geometry.FiniteGradedFreeLayer as Degree
import HopfInvariantOne.Geometry.FiniteAdamsStages as Stages

module Window (base w : ℕ) (room : w ≤ base) where
  private module T = Stages.Window base w room using (Layer)
  module Row {h : ℕ} {X : Pointed₀} (layer : T.Layer h X) (range : G.Cutoffs) (s : ℕ) where
    private
      module L = T.Layer layer using (L; a; k; degree; offset; obs; weak; minimum; simple)
      module E = Ext.Window.Row base w room layer range s using (Values; module By)
      module Y = Ext.Bar range s using (Y; action)
      module F (r : ℕ) = Bar.In range r using (B; free-leading; positive-leading)
      module R = Raw.At L.obs (suc L.k) (suc L.k) (suc L.k) L.weak L.minimum L.minimum L.simple L.minimum using (layer; module G)
    open EMCoordinates L.L using (count; degree)
    private
      Positive : (u : ℕ) → F.free-leading u s .fst → Type₀
      Positive u x = Σ[ z ∈ F.B u (suc s) .fst ] (F.positive-leading u s .fst z ≡ x)
      cast-positive : {u v : ℕ} (p : u ≡ v) (x : F.free-leading u s .fst) → Positive u x →
        Positive v (subst (λ d → Y.Y d .fst) p x)
      cast-positive {u} p x z = J (λ v p → Positive v (subst (λ d → Y.Y d .fst) p x))
        (z .fst , z .snd ∙ sym (substRefl x)) p
      module Kernel (d : ℕ) where
        H = coHomRedGr d ℤ/2 R.layer
        D = HomAbGroup H ℤ/2
        Labels = Σ (Fin count) (λ j → Slot.Label (degree j) d)
        index = Σ Labels (λ i → ¬ (degree (i .fst) ≡ d))
        tests : AbGroupHom D (ΠAbGroup {X = index} λ _ → ℤ/2)
        tests .fst f ((j , v) , _) = f .fst (coHomFun∙ d (R.G.P.projection j) (Slot.Shift.word (degree j) d v))
        tests .snd = makeIsGroupHom λ _ _ → refl
        forms = Group→AbGroup (kerGroup tests) (λ x y → kerGroup≡ tests (AbGroupStr.+Comm (D .snd) (x .fst) (y .fst)))
    module By (values : E.Values) (t : ℕ) (b : t ≤ w) where
      private
        d = L.a + t
        module K = Kernel d
        module B = Forms.At (F.B t s) (F.B t (suc s)) ℤ/2 using (Forms; form-equal; vanishes)
        module V = E.By values t b using (extend; evaluates; module E)
        module Functional (f : B.Forms .fst) where
          raw = compGroupHom V.extend (f .fst)
          kills : ∀ x → Positive t x → f .fst .fst x ≡ AbGroupStr.0g (ℤ/2 .snd)
          kills x (z , eq) = cong (f .fst .fst) (sym eq) ∙ B.vanishes f z
          axis : (i : K.index) → K.tests .fst raw i ≡ AbGroupStr.0g (ℤ/2 .snd)
          axis ((j , [] , ok , eq) , ne) = Empty.rec (ne (sym (+-zero (degree j)) ∙ eq))
          axis ((j , (zero ∷ tail) , ok , eq) , ne) = Empty.rec (¬-<-zero (ok .fst))
          axis ((j , (suc a ∷ tail) , ok , eq) , ne) = cong (f .fst .fst) (V.evaluates (j , v)) ∙ kills _ in-positive
            where
            v : Slot.Label (degree j) d
            v = (suc a ∷ tail) , ok , eq
            g = L.offset j
            e = suc (a + Word.degree tail)
            θ : A.BasisWord e
            θ = v .fst , ok , refl
            z : Y.Y g .fst
            z = values j
            q : g + e ≡ t
            q = Degree.Shift.lower L.a g (degree j) t (L.degree j) v .snd .snd
            start : Y.Y (e + g) .fst
            start = P.At.action range (a + Word.degree tail) θ g s .fst z
            first : Positive (e + g) start
            first = start .snd , refl
            in-positive = cast-positive q (Y.action g e θ z) (cast-positive (+-comm e g) start first)
      finite : AbGroupHom B.Forms K.forms
      finite .fst f .fst = Functional.raw f
      finite .fst f .snd = funExt (Functional.axis f)
      finite .snd = makeIsGroupHom λ _ _ → kerGroup≡ K.tests (GroupHom≡ refl)
      private
        eval-shift : {u v : ℕ} (p : u ≡ v) (h : AbGroupHom B.Forms (Kernel.forms v))
          (f : B.Forms .fst) (x : Kernel.H u .fst) →
          (subst (λ m → AbGroupHom B.Forms (Kernel.forms m)) (sym p) h) .fst f .fst .fst x
          ≡ h .fst f .fst .fst (subst (λ m → Kernel.H m .fst) p x)
        eval-shift {u} p = J (λ v p → (h : AbGroupHom B.Forms (Kernel.forms v)) (f : B.Forms .fst) (x : Kernel.H u .fst) →
             (subst (λ m → AbGroupHom B.Forms (Kernel.forms m)) (sym p) h) .fst f .fst .fst x
             ≡ h .fst f .fst .fst (subst (λ m → Kernel.H m .fst) p x))
          (λ h f x → cong (λ z → z .fst f .fst .fst x) (substRefl {B = λ m → AbGroupHom B.Forms (Kernel.forms m)} h)
            ∙ cong (h .fst f .fst .fst) (sym (substRefl {B = λ m → Kernel.H m .fst} x))) p
      module In (n : ℕ) (grade : 3 + n ≡ d) where
        private
          module D = Test.Window.Row.In base w room layer n t b grade using (forms; chart; relative)
          module Q = Full.Layer L.obs n using (module F; π)
          shift : AbGroupHom B.Forms D.forms
          shift = subst (λ u → AbGroupHom B.Forms (Kernel.forms u)) (sym grade) finite
        full : AbGroupHom B.Forms Q.F.G
        full = compGroupHom shift (GroupEquiv→GroupHom (invGroupEquiv D.chart))
        relative : AbGroupHom B.Forms Q.π
        relative = compGroupHom shift (GroupEquiv→GroupHom (invGroupEquiv D.relative))
        on-class : (f : B.Forms .fst) (x : Kernel.H (3 + n) .fst) →
          full .fst f .fst .fst x ≡ f .fst .fst (V.extend .fst (subst (λ m → Kernel.H m .fst) grade x))
        on-class f x = cong (λ z → z .fst .fst x) (secEq (D.chart .fst) (shift .fst f))
          ∙ eval-shift grade finite f x
