{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module FirstColumnDegree where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Nat.Base using (ℕ)
open import Cubical.Data.Int using (ℤ; pos; -_; abs; abs→⊎; -Involutive)
open import Cubical.Data.Sum using (inl; inr)
open import Cubical.Data.Sigma using (ΣPathP)
open import Cubical.HITs.Sn using (S₊; S₊∙; sphereConnected)
import Cubical.HITs.PropositionalTruncation as PT
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.Truncation as Tr
open import Cubical.Homotopy.Connected using (isConnectedSubtr; isConnectedPath; isConnectedPathP)
open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom)
open import HopfStable.PositiveHopf using (degree-basis; degree-basis-at-one)
open import Cubical.Foundations.Equiv using (invEq; retEq)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms using (GroupHom; GroupIso; IsGroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom; GroupEquiv→GroupIso; invGroupEquiv)
open import Cubical.Algebra.Group.Instances.Int using (ℤGroup)
open import Cubical.Algebra.Group.ZAction using (homPresℤ·; rUnitℤ·ℤ; _ℤ[_]·_)
open import FirstColumnPullback using (module FirstColumn)
open import BoundaryLift using (pinchMultiple; pinchMultiple-class)

private
  S = S₊∙ 7
  abstract
    basis : GroupIso (π'Gr 6 S) ℤGroup
    basis = GroupEquiv→GroupIso (invGroupEquiv (degree-basis 6))

    at-one : Iso.fun (fst basis) ST.∣ idfun∙ S ∣₂ ≡ pos 1
    at-one = cong (invEq (fst (degree-basis 6))) (sym (degree-basis-at-one 6))
      ∙ retEq (fst (degree-basis 6)) (pos 1)
  degIso = fst basis
  degHom : GroupHom (π'Gr 6 S) ℤGroup
  degHom = Iso.fun degIso , snd basis

degree-iso : GroupIso (π'Gr 6 (S₊∙ 7)) ℤGroup
degree-iso = basis

degree : (S →∙ S) → ℤ
degree u = Iso.fun (fst degree-iso) ST.∣ u ∣₂

degree-id : degree (idfun∙ (S₊∙ 7)) ≡ pos 1
degree-id = at-one

module Degree (h f : S →∙ S₊∙ 4) where
  module C = FirstColumn h f

  -- An ordinary homotopy between the column images suffices.  The two
  -- basepoint choices are available merely by connectivity of S⁷ and S⁴.
  module Ordinary (u : S →∙ S) (v : S₊ 7 → S₊ 7)
    (together : (x : S₊ 7) → fst h (v x) ≡ fst f (fst u x)) where

    frame : PT.∥ C.Completion.FirstLift u ∥₁
    frame = Tr.rec PT.squash₁ choose-point
      (fst (isConnectedPath 1 (isConnectedSubtr 2 6 (sphereConnected 7)) _ _))
      where
      choose-point : v (pt S) ≡ pt S → PT.∥ C.Completion.FirstLift u ∥₁
      choose-point vp = Tr.rec PT.squash₁
        (λ sq → PT.∣ C.Completion.assemble u ((v , vp) , ΣPathP (funExt together , sq)) ∣₁)
        (fst (isConnectedPathP 1
          (isConnectedPath 2 (isConnectedSubtr 3 2 (sphereConnected 4)) _ _) _ _))

  module Signed (k : ℕ) where
    private
      D = π'Gr 6 C.Frames
      post = π'∘∙Hom 6 C.first
      d = compGroupHom post degHom
      model = pinchMultiple k (idfun∙ S)

      calibrated : degree model ≡ pos k
      calibrated = cong (fst degHom) (sym (pinchMultiple-class 6 k (idfun∙ S)))
        ∙ homPresℤ· degHom ST.∣ idfun∙ S ∣₂ (pos k)
        ∙ cong (pos k ℤ[ ℤGroup ]·_) at-one ∙ rUnitℤ·ℤ (pos k)

      positive : (x : fst D) → fst d x ≡ pos k → C.FirstLES.PointedLift k
      positive = ST.elim (λ _ → isProp→isSet (isPropΠ (λ _ → PT.squash₁))) λ c p →
        PT.map (λ q → c , q) (Iso.fun ST.PathIdTrunc₀Iso
          (sym (Iso.ret degIso _) ∙ cong (Iso.inv degIso) (p ∙ sym calibrated)
          ∙ Iso.ret degIso _))

    class→lift : (x : fst D) → abs (fst d x) ≡ k → C.FirstLES.PointedLift k
    class→lift x p with abs→⊎ (fst d x) k p
    ... | inl q = positive x q
    ... | inr q = positive (GroupStr.inv (snd D) x)
      (IsGroupHom.presinv (snd d) x ∙ cong -_ q ∙ -Involutive (pos k))

    frame→lift : (c : S →∙ C.Frames) → abs (degree (C.first ∘∙ c)) ≡ k
      → C.FirstLES.PointedLift k
    frame→lift c = class→lift ST.∣ c ∣₂

    ordinary→lift : (u : S →∙ S) (v : S₊ 7 → S₊ 7)
      → ((x : S₊ 7) → fst h (v x) ≡ fst f (fst u x))
      → abs (degree u) ≡ k → C.FirstLES.PointedLift k
    ordinary→lift u v together deg = PT.rec PT.squash₁
      (λ { (c , q) → frame→lift c (cong (λ m → abs (degree m)) q ∙ deg) })
      (Ordinary.frame u v together)
