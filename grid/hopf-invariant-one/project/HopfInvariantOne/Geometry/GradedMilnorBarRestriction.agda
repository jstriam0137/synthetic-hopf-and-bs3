{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.GradedMilnorBarRestriction where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Equiv
open import Cubical.Data.Nat using (ℕ; suc; injSuc; isSetℕ)
open import Cubical.Data.Bool using (false; true; Bool)
open import Cubical.Data.Sigma using (Σ≡Prop)
open import Cubical.Data.FinSet.Properties using (isFinSet→Discrete)
open import Cubical.Relation.Nullary using (¬_; Dec; yes; no)
import Cubical.Data.Empty as Empty
import Cubical.Data.FinData.Base as Fin
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.Hom using (HomAbGroup)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom; makeIsGroupHom; GroupEquiv→GroupHom; compGroupEquiv; invGroupEquiv)
open import Cubical.Algebra.Group.Subgroup using (kerGroup≡)
open import HopfInvariantOne.Algebra.AugmentedTensorContraction using (Scalars)
import HopfInvariantOne.Algebra.MilnorBigraded as BG
import HopfInvariantOne.Algebra.MilnorNormalized as MN
import HopfInvariantOne.Algebra.FinitePositiveDegreeProfiles as Profiles
import HopfInvariantOne.Algebra.MilnorPositiveDegreePartition as Partition
import HopfInvariantOne.Algebra.MilnorPositiveGradedRows as Graded
import HopfInvariantOne.Algebra.DirectSumSelection as DS
import Cubical.Algebra.DirectSum.DirectSumHIT.UniversalProperty as UP
import HopfInvariantOne.Geometry.StableMilnorBarCoordinates as A
import HopfInvariantOne.Geometry.GradedStableMilnorBarCochains as Global

module At (range : Global.Cutoffs) (n d : ℕ) where
  module I = Global.In range using (slots; tuple; untuple)
  module T = Global.In.At range n d using (Bar; lists; module Sum; module Read; comparison)
  module P = Partition.At n d using (Profile; module M)
  module G = Graded.At n d using (module P; module Free; Rows; basis; representative)
  module Fiber (p : P.Profile) where
    ss = T.lists p
    module M = P.M p
    module D = A.Multidegree ss
    -- A free linear map induced directly by the tuple of slot labels.
    module Labels = DS.Construction (A.Indices ss) (λ _ → Scalars)
    relabel = UP.⊕HIT→H-hom M.Rows M.Free.Carrier M.Free.structure Labels.Total
      (λ r → Labels.basis (I.tuple n (p .fst) r))
    evaluate : AbGroupHom M.B.Selected.Group (HomAbGroup (A.Bar ss) Scalars)
    evaluate = compGroupHom (GroupEquiv→GroupHom (invGroupEquiv M.basis)) (compGroupHom relabel (GroupEquiv→GroupHom D.basis))
    local : AbGroupHom (BG.N d n) (HomAbGroup (A.Bar ss) Scalars)
    local = compGroupHom (compGroupHom (compGroupHom (BG.include d n) (MN.include n)) M.B.Selected.project) evaluate
    coordinate : ∀ r x → evaluate .fst (M.basis .fst .fst (M.Free.basis r .fst true)) .fst x ≡ A.coordinates ss .fst .fst x (I.tuple n (p .fst) r)
    coordinate r x = cong (λ z → D.basis .fst .fst (relabel .fst z) .fst x) (retEq (M.basis .fst) (M.Free.basis r .fst true))
      ∙ cong (λ f → f .fst x) (D.D.on-generator (I.tuple n (p .fst) r))
    at : (x : A.Bar ss .fst) → AbGroupHom (BG.N d n) Scalars
    at x = compGroupHom local ((λ f → f .fst x) , makeIsGroupHom λ _ _ → refl)
    full : (x : A.Bar ss .fst) → AbGroupHom (BG.N d n) Scalars
    full x = compGroupHom (GroupEquiv→GroupHom T.comparison)
      ((λ f → f .fst (T.Sum.basis p .fst x)) , makeIsGroupHom λ _ _ → refl)
  private
    module Row (r : G.Rows) where
      module R = T.Read r
      module H = Fiber R.q
      m = G.P.encode (r .fst)
      same : (x : A.Bar H.ss .fst) → H.full x .fst R.monomial ≡ H.at x .fst R.monomial
      same x = R.on-profile x ∙ sym (H.coordinate R.position x) ∙ cong (λ t → H.evaluate .fst t .fst x) (kerGroup≡ H.M.B.Selected.discard
        (H.M.representative R.position ∙ sym (H.M.B.S.select-included H.M.keep m (H.M.selected R.position))
          ∙ sym (cong (H.M.B.S.select H.M.keep .fst) (G.representative r))))
      module Other (p : P.Profile) (ne : ¬ (p ≡ R.q)) where
        module J = Fiber p
        miss : J.M.keep m ≡ false
        miss = decide (J.M.keep m) refl
          where
          equal : J.M.keep m ≡ true → p ≡ R.q
          equal e = Σ≡Prop (λ _ → isSetℕ _ _) (funExt λ i → injSuc (sym (Iso.inv J.M.index (m , e) i .snd .snd)
            ∙ cong (λ rows → Graded.At.slot-degree n d rows i) (Iso.ret G.P.presentation (r .fst)) ∙ R.position i .snd .snd))
          decide : (b : Bool) → J.M.keep m ≡ b → J.M.keep m ≡ false
          decide true e = Empty.rec (ne (equal e))
          decide false e = e
        off : (x : A.Bar J.ss .fst) → J.full x .fst R.monomial ≡ J.at x .fst R.monomial
        off x = R.off-profile p ne x ∙ sym (cong (λ f → f .fst x) (IsGroupHom.pres1 (J.evaluate .snd)))
          ∙ cong (λ t → J.evaluate .fst t .fst x) (kerGroup≡ J.M.B.Selected.discard
            (sym (J.M.B.S.select-excluded J.M.keep m miss) ∙ sym (cong (J.M.B.S.select J.M.keep .fst) (G.representative r))))
      each : ∀ p x → Fiber.full p x .fst R.monomial ≡ Fiber.at p x .fst R.monomial
      each p = decide (isFinSet→Discrete (Profiles.At.finite n d) p R.q)
        where
        decide : Dec (p ≡ R.q) → ∀ x → Fiber.full p x .fst R.monomial ≡ Fiber.at p x .fst R.monomial
        decide (yes e) = subst (λ z → ∀ x → Fiber.full z x .fst R.monomial ≡ Fiber.at z x .fst R.monomial) (sym e) same
        decide (no ne) = Other.off p ne
  module On (p : P.Profile) (x : A.Bar (T.lists p) .fst) where
    private
      h = Fiber.full p x
      g = Fiber.at p x
      c = GroupEquiv→GroupHom G.basis
      f = compGroupHom c h
      k = compGroupHom c g
      axes : ∀ r b → f .fst (G.Free.basis r .fst b) ≡ k .fst (G.Free.basis r .fst b)
      axes r true = Row.each r p x
      axes r false = IsGroupHom.pres1 (compGroupHom (G.Free.basis r) f .snd) ∙ sym (IsGroupHom.pres1 (compGroupHom (G.Free.basis r) k .snd))
    restrict : ∀ z → T.comparison .fst .fst z .fst (T.Sum.basis p .fst x) ≡ Fiber.local p .fst z .fst x
    restrict z = cong (h .fst) (sym (secEq (G.basis .fst) z)) ∙ G.Free.hom-agreement Scalars f k axes (invEq (G.basis .fst) z) ∙ cong (g .fst) (secEq (G.basis .fst) z)
