{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module MooreLetters where

-- For a the three-class of stem three, lift a to the Moore space
-- and compute both the product with a and the next coextension.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.HITs.Sn using (S₊∙)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom; 1π'; π'-comm)
open import Cubical.Homotopy.Group.SuspensionMap using (suspMap)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (idGroupHom)
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import StableStems.Range using (module Stem)
open import StableStems.Vanishing using (fourth-stem)
open import StemSeven.TorsionTransfer using (module Torsion)
open import StemSeven.Cyclic120 using (module Chart)
open import StemThree.TwoPrimaryReadout using (multiply)
open import MarkedSeventh using (seventh-stem)
open import HigherStems.ScalarComposition using (degree; source-degree)
open import HigherStems.TodaNullVariation using (module SameLeftClass)
open import BetaOne as B using (α₁)
open import SeventhSigns using (module First; module Next; module Last; next-middle)
open import MooreThirteen using (M; d; q; inc; low; Z)
import HigherStems.TodaNaturality as Natural
import HigherStems.Toda as Toda
import MooreShuffle
import Cubical.Foundations.Isomorphism
import NineSpectrumShuffle
import TodaCoset
import StemSeven.EtaPre as Pre
open ST using (∣_∣₂)
open IsGroupHom

a = α₁ 8
c = α₁ 11
h = α₁ 12
j = α₁ 15
δ = degree 16 3
Y = π'Gr 19 M
pre = Pre.With.At.by j M
module F = MooreShuffle.With a c
module Z₀ = GroupStr (snd Z)
module D = GroupStr (snd First.G)
module K = GroupStr (snd Y)
module H = GroupStr (snd Next.G)
module Tst = TodaCoset.For (α₁ 9) δ h
module Single = Tst.Read idGroupHom
  (λ x → cong (fst Tst.pre) (isContr→isProp (fourth-stem 8) x _) ∙ pres1 (snd Tst.pre))
  (λ x → cong (fst Tst.post) (isContr→isProp (fourth-stem 11) x _) ∙ pres1 (snd Tst.post))

module At (s : First.Signs) where
  module A = First.Signs s
  b = A.x
  LiftU = F.Data (fst A.left)

  abstract
    exists : T.∥ LiftU ∥₁
    exists = F.lift-class _ (snd A.left)

    live : ¬ (b ≡ 1π' 20)
    live e = A.live (sym (D.·IdR _) ∙ cong (A.y D.·_) (sym e) ∙ A.front)

    period : pos 3 ℤ[ First.G ]· b ≡ 1π' 20
    period = sym (multiply First.G _ 3 80) ∙ Chart.period 239 _ (seventh-stem 4) _

  module With (w : LiftU) (three : (x : fst (π'Gr 16 M)) → pos 3 ℤ[ π'Gr 16 M ]· x ≡ 1π' 17) where
    U = fst w
    act = π'∘∙Hom 23 U
    module V = Toda.Bracket U δ h
    module Q = Natural.Post q U δ h
    module Move = SameLeftClass (q ∘∙ U) (α₁ 9) δ h
    module Shuffle = NineSpectrumShuffle.At U δ h j
    module C = TodaCoset.For δ h j
    module E = TodaCoset.For U δ h
    private
      inc₇ = π'∘∙Hom 19 inc
      z = ∣ U ∘∙ h ∣₂
      abstract
        triple : pos 3 ℤ[ Y ]· z ≡ 1π' 20
        triple = sym (homPresℤ· (π'∘∙Hom 19 U) ∣ h ∣₂ (pos 3))
          ∙ cong (fst (π'∘∙Hom 19 U)) (B.three 12) ∙ pres1 (snd (π'∘∙Hom 19 U))

        indiv : z ≡ K.inv (fst inc₇ (fst A.left))
        indiv = cong (fst (π'∘∙Hom 19 U)) (sym (B.step 11)) ∙ snd (snd w)

        left-null : ∣ U ∘∙ δ ∣₂ ≡ 1π' 17
        left-null = source-degree 16 3 U ∙ three ∣ U ∣₂

    abstract
      product : fst inc₇ b ≡ ∣ U ∘∙ h ∣₂
      product = homPresℤ· inc₇ _ (pos 80) ∙ cong (pos 80 ℤ[ Y ]·_)
        (sym (GroupTheory.invInv Y _) ∙ cong K.inv (sym indiv))
        ∙ presinv (snd (Torsion.scale Y (π'-comm 18 {A = M}) 80)) z
        ∙ sym (GroupTheory.invUniqueL Y {g = z} {h = pos 80 ℤ[ Y ]· z} (multiply Y z 27 3 ∙ cong (pos 27 ℤ[ Y ]·_) triple
          ∙ rUnitℤ· Y _))

      top : (v : V.Candidate) → pos 80 ℤ[ Next.G ]· fst (π'∘∙Hom 20 q) (fst v)
        ≡ fst (fst (Stem.step 7 4)) b
      top (x , m) = cong (pos 80 ℤ[ Next.G ]·_) (Single.independent
        (_ , Move.member (fst (snd w) ∙ B.step 8) _ (Q.member x m)) (fst (next-middle s)))
        ∙ snd (next-middle s)

      next : (l : Last.L.Candidate) → T.∥ Σ[ v ∈ V.Candidate ]
        fst pre (fst v) ≡ Z₀.inv (fst act (fst l)) ∥₁
      next (x , m) = T.map2 (λ { p (t , r , e) →
        (Shuffle.L.value p t , transport (E.B.agree _) T.∣ p , t , refl ∣₁) ,
        Shuffle.With.shuffle p t r low ∙ cong (λ z → Z₀.inv (fst act z)) e })
        (Cubical.Foundations.Isomorphism.Iso.fun ST.PathIdTrunc₀Iso left-null)
        (transport (sym (C.B.agree x)) m)
