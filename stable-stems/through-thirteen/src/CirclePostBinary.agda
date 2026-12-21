{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module CirclePostBinary where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function using (_∘_; idfun)
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (invEq; secEq)
open import Cubical.Data.Nat using (ℕ; suc; _+_; _·_; ·-identityʳ; ·-comm; _∸_)
open import Cubical.Data.Nat.Order using (_≤_)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Unit using (tt)
open import Cubical.HITs.Sn using (S₊; S₊∙; ptSn; sphereConnected)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST

open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'∘∙Hom; 1π')
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInIm; isInKer; GroupHom; GroupEquiv)
open import Cubical.Algebra.Group.MorphismProperties using (makeIsGroupHom; idGroupHom)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
open import Cubical.Algebra.Group.Instances.Int using (ℤGroup)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; distrℤ·; rUnitℤ·)
open import StemSeven.Cyclic120 using (module Chart)
open import StemThree.FiniteFamilyBound
open import StemThree.TwoPrimaryReadout using (multiply)
open IsGroupHom

-- Only two residues of the last cyclic quotient can contribute
-- to the involutions. No choice of a splitting is needed.
open import Cubical.Foundations.HLevels using (isProp×)
open import Cubical.Data.Sigma using (Σ≡Prop)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
open import Cubical.Homotopy.Group.Base using (π'-comm)
open import StemSeven.TorsionTransfer using (Comm; module Torsion; inverse)
open import EightIncidence using (Model; stages)
open import NuConeExact using (bottom; Cone; Cν)
open import ThirteenJames using (Stable)
import CircleLayer as Base
import CirclePostImage
import CircleAssembly
import CircleInvolutions as I
import CircleFourth as Four
import CircleLastPair
import CyclicInvolutions

module After {H : Group₀} (c : Comm H) (f : GroupHom Stable H) where
  module V = GroupStr (snd H)
  open I.After f using (P; X)
  module On (s : Model) where
    open I.On s using (module R; K)
    open CircleAssembly.On s using (module A₇; module A₈)
    A = π'Gr 27 (Base.S A₇.B)
    i = π'∘∙Hom 27 A₈.i
    q = π'∘∙Hom 27 A₈.E.j
    send = compGroupHom R.send f
    h = compGroupHom send (Torsion.scale H c 9)
    module M = CyclicInvolutions.Along c i q A₈.E.kernel h
    low = compGroupHom i send

    abstract
      compare : (x : fst A) →
        fst (π'∘∙Hom 27 (R.f ∘∙ A₈.i)) x ≡ fst R.send (fst i x)
      compare = ST.elim (λ _ → ST.isSetPathImplicit) λ g → cong ST.∣_∣₂ (∘∙-assoc R.f A₈.i g)

      below : ImageBound 32 (fst h ∘ fst i)
      below = image-via _ (fst low ∘ (pos 9 ℤ[ A ]·_))
        (λ x → T.∣ x , homPresℤ· low x (pos 9) ∣₁)
        (image-via _ (fst f ∘ (fst (π'∘∙Hom 27 (R.f ∘∙ A₈.i)) ∘ (pos 9 ℤ[ A ]·_)))
          (λ x → T.∣ x , cong (fst f) (compare (pos 9 ℤ[ A ]· x)) ∣₁)
          (image-postcompose (fst (π'∘∙Hom 27 (R.f ∘∙ A₈.i)) ∘ (pos 9 ℤ[ A ]·_)) (fst f) (CirclePostImage.On.Binary.seven s (R.f ∘∙ A₈.i))))

      preimage : (x : X) → isInIm M.output (fst x)
      preimage (x , t , m) = T.rec T.squash₁ (λ { (v , e) →
        T.map (λ { (z , p) → give z (cong (fst f) p ∙ e) }) (R.factors v) }) m
        where
        give : (z : fst K) → fst send z ≡ x → Σ[ a ∈ fst M.H ] fst M.output a ≡ x
        give z p = let w = cong (pos 9 ℤ[ H ]·_) p ∙ sym (V.·IdR _)
                         ∙ snd (inverse 2 9 1 4 refl) H x t in
          (z , cong (pos 2 ℤ[ H ]·_) w ∙ t) , w

      small : ImageBound 64 (fst {B = P})
      small = image-via (fst {B = P}) (fst M.output) preimage
        (M.small (CircleLastPair.On.cyclic s) 32 below)

  abstract
    bound : Bound 64 X
    bound l u = T.rec T.squash₁ (λ s → T.map (λ { (lab , p) → lab , λ i j e → Σ≡Prop
      (λ _ → isProp× (V.is-set _ _) T.squash₁) (p i j e) }) (On.small s l u)) stages

module StableImage = After (π'-comm 26 {A = S₊∙ 15}) (idGroupHom {G = Stable})
module ConeImage = After (π'-comm 26 {A = Cν}) bottom

abstract
  fourth : Bound 64 Four.Classes
  fourth l u = T.map (λ { (lab , p) → lab , λ i j e →
    Σ≡Prop (λ _ → isProp× (GroupStr.is-set (snd Cone) _ _) T.squash₁) (cong fst (p i j e)) })
    (ConeImage.bound l (promote ∘ u))
    where
    promote : Four.Classes → I.ConeImage.X
    promote (x , t , m) = x , t , T.map (λ { (v , e) → Four.project v , sym (Four.compare v) ∙ e }) m
