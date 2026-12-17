{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ThirdShuffle where

-- The two companion brackets on the seven-sphere have opposite
-- residues. A witness-sensitive shuffle kills the precomposition
-- of the sum in the second James stage, for every defining system.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.HITs.Sn using (S₊∙; sphereConnected)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.HITs.SetTruncation as ST using (∣_∣₂)
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.Group.Base using (π'Gr; π'-comm; π'∘∙Hom; 1π')
open import Cubical.Homotopy.Group.SuspensionMap using (suspMap)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInKer)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import HigherStems.ScalarComposition using (degree; target-degree)
open import HigherStems.HopfPrimary using (module Three)
open import StemSeven.TorsionTransfer using (inverse)
open import BS3OctonionicProjection using (projection; spherical)
open import BetaOne as B using (α₁)
open import SuspensionComposition using (iterate)
open import ThirdStageRaise using (module M; module L; middle; left)
import StemSeven.JamesReading as J
import StemSeven.Parity as P
import StemSeven.EtaPre as Eta
import HigherStems.Toda as Toda
import BetaSeven
import ThirdSigned
import NineSpectrumShuffle
import TodaCoset

private
  open IsGroupHom
  D = π'Gr 13 (S₊∙ 7)
  E = iterate 13 6 2
  module A = GroupStr (snd D)
  g = α₁ 2
  c = α₁ 5
  d = degree 9 3
  e = degree 6 3
  abstract
    together : (m : M.Candidate) (l : L.Candidate) →
      pos 80 ℤ[ D ]· (fst m A.· fst l) ≡ A.1g
    together (x , m) (y , l) = P.On.mono projection spherical _
      (homPresℤ· E _ (pos 80) ∙ cong (pos 80 ℤ[ ThirdSigned.H ]·_) (pres· (snd E) x y)
      ∙ ThirdSigned.left-sum (_ , middle x m) (_ , left y l))

    first-null : T.∥ d ∘∙ c ≡ const∙ _ _ ∥₁
    first-null = Iso.fun ST.PathIdTrunc₀Iso
      (cong (fst (π'∘∙Hom 12 d)) (sym (B.step 4)) ∙ target-degree (α₁ 4) 3
        ∙ cong (pos 3 ℤ[ Three.G 5 ]·_) (B.step 4) ∙ B.three 5)

    second-null : T.∥ g ∘∙ c ≡ const∙ _ _ ∥₁
    second-null = T.rec T.squash₁ (λ v → T.map (λ w → fst (fst w)) (snd v)) BetaSeven.exists

    connected : isConnected 3 (typ J.stage)
    connected = connectedFunPresConnected 3 {f = fst J.read-word}
      (isConnectedSubtr 3 2 (isConnectedPath 5 (sphereConnected 5) _ _))
      (isConnectedFunSubtr 3 9 _ J.M.read-connected)

H = π'Gr 10 J.stage
G = π'Gr 13 J.stage
precompose = Eta.With.At.by c J.stage

module At (y : S₊∙ 7 →∙ J.stage) where
  module U = Toda.Bracket y g d
  module V = Toda.Bracket y e g
  private
    module X = GroupStr (snd G)
    module Y = GroupStr (snd H)
    module F = NineSpectrumShuffle.At y g d c
    module K = NineSpectrumShuffle.At y e g c
    module C = TodaCoset.For y g d
    module C' = TodaCoset.For y e g
    module D₁ = TodaCoset.For g d c
    module D₂ = TodaCoset.For e g c
    act = π'∘∙Hom 13 y
    module W = GroupTheory G

    abstract
      first : (u : U.Candidate) → T.∥ Σ[ m ∈ M.Candidate ]
        fst precompose (fst u) ≡ X.inv (fst act (fst m)) ∥₁
      first (x , p) = T.map2 (λ { (a , b , h) r →
        (F.R.value b r , transport (D₁.B.agree _) T.∣ b , r , refl ∣₁) ,
        cong (fst precompose) (sym h) ∙ F.With.shuffle a b r connected })
        (transport (sym (C.B.agree x)) p) first-null

      second : (v : V.Candidate) → T.∥ Σ[ l ∈ L.Candidate ]
        fst precompose (fst v) ≡ X.inv (fst act (fst l)) ∥₁
      second (x , p) = T.map2 (λ { (a , b , h) r →
        (K.R.value b r , transport (D₂.B.agree _) T.∣ b , r , refl ∣₁) ,
        cong (fst precompose) (sym h) ∙ K.With.shuffle a b r connected })
        (transport (sym (C'.B.agree x)) p) second-null

      paired : (m : M.Candidate) (l : L.Candidate) →
        pos 80 ℤ[ G ]· (X.inv (fst act (fst m)) X.· X.inv (fst act (fst l))) ≡ X.1g
      paired m l = cong (pos 80 ℤ[ G ]·_) (π'-comm 12 {A = J.stage} _ _
        ∙ sym (W.invDistr _ _) ∙ cong X.inv (sym (pres· (snd act) (fst m) (fst l)))
        ∙ sym (presinv (snd act) _))
        ∙ sym (homPresℤ· act _ (pos 80))
        ∙ cong (fst act) (presinv (snd scale) (fst m A.· fst l) ∙ cong A.inv (together m l)
          ∙ GroupTheory.inv1g D) ∙ pres1 (snd act)
        where
        open import StemSeven.TorsionTransfer using (module Torsion)
        open import Cubical.Algebra.Group.Morphisms using (GroupHom)
        scale : GroupHom D D
        scale = Torsion.scale D (π'-comm 12 {A = S₊∙ 7}) 80

      three : (x : fst H) → pos 3 ℤ[ G ]· fst precompose x ≡ X.1g
      three = ST.elim (λ _ → ST.isSetPathImplicit) λ v →
        sym (homPresℤ· (π'∘∙Hom 13 v) ∣ suspMap 12 c ∣₂ (pos 3))
        ∙ cong (fst (π'∘∙Hom 13 v))
          (cong (pos 3 ℤ[ Three.G 6 ]·_) (B.step 5) ∙ B.three 6) ∙ pres1 (snd (π'∘∙Hom 13 v))

  abstract
    pre : (u : U.Candidate) (v : V.Candidate) → isInKer precompose (fst u Y.· fst v)
    pre u v = T.rec2 (X.is-set _ _) (λ { (m , a) (l , b) →
      sym (snd (inverse 3 80 2 53 refl) G _ (three (fst u Y.· fst v)))
      ∙ cong (pos 2 ℤ[ G ]·_) (cong (pos 80 ℤ[ G ]·_) (pres· (snd precompose) _ _
        ∙ cong₂ X._·_ a b) ∙ paired m l) ∙ rUnitℤ· G (pos 2) }) (first u) (second v)
