{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module MooreEtaCellExtension where

-- The top-cell projection is onto the sixth stem. Its kernel is
-- the Moore image. Every lift of ν² has double the marked class iε.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (invEq; secEq; retEq)
open import Cubical.Data.Sum.Base as Sum using (_⊎_)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Unit using (tt)
open import Cubical.Relation.Nullary using (¬_)
import Cubical.Data.Empty as Empty
open import Cubical.HITs.Sn using (S₊∙; sphereConnected)
open import Cubical.HITs.Susp using (merid)
open import Cubical.HITs.SetTruncation as ST using (∣_∣₂)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom; π'-comm; 1π')
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import StableStems.SixthRange using (module At; generator)
open import StemSeven.TorsionTransfer using (module Torsion)
open import StemSeven.JamesCyclicImage using (module Argument)
open import NineGeometric using (A)
open import NineGeometricKernel using (b)
open import MuClassification using (simultaneous; module Charts)
open import NinthStemCandidate using (middle)
open import MooreEta using (M; H)
open import MooreEtaCell
open import MooreEtaCellDouble using (root; shift; twice; live)
open import MooreDetector using (iε)
open import MooreLiftChoice using (split)
open import Cubical.Data.Sigma using (≡-×)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤ/2-elim)
open import Cubical.Algebra.Group.MorphismProperties using (GroupEquiv→GroupHom)
open import MuClassification using (C₂)
import NineSplitting as S
import JamesExact
import NineJamesFour as Four
open IsGroupHom

private
  module X = GroupStr (snd Target)
  module B = GroupStr (snd A)
  module Q = GroupStr (snd (π'Gr 19 (S₊∙ 14)))
  cM : isConnected 13 (typ M)
  cM = isConnectedCofib 11 {f = fst middle}
    (isConnectedFunCancel' (fst middle) (λ _ → tt) 12
      (isConnected→isConnectedFun _ (sphereConnected 12))
      (isConnected→isConnectedFun _ (isConnectedSubtr 12 1 (sphereConnected 12))))
  module Cell = JamesExact.Cell 10 cM 11 attaching
  module D = Torsion Target (π'-comm 18 {A = Y}) 2

top = π'∘∙Hom 19 Cell.project
ν² = ∣ generator 6 ∣₂

abstract
  bottom : (x : fst H) → isInKer top (fst forget x)
  bottom = ST.elim (λ _ → ST.isSetPathImplicit) λ u →
    cong ∣_∣₂ (constantPointed≡ (Cell.project ∘∙ (inc ∘∙ u))
      (funExt λ _ → sym (merid (pt (S₊∙ 13)))))

  exact : (x : fst Target) → isInKer top x → isInIm forget x
  exact = Cell.At.exact 19 (4 , refl)

  killed : (x : fst Target) → isInKer top x → isInKer D.scale x
  killed x h = T.rec (X.is-set _ _) (λ { (v , p) → cong (fst D.scale) (sym p)
    ∙ sym (homPresℤ· forget v (pos 2)) ∙ cong (fst forget) (exponent v) ∙ pres1 (snd forget) }) (exact x h)
    where
    two : (v : fst A) → pos 2 ℤ[ A ]· v ≡ B.1g
    two v = T.rec (B.is-set _ _)
      (λ t → Four.Mark.exponent A b (Charts.twelve-three t , Charts.mark t) v) simultaneous
    first : (u : fst C₂) → pos 2 ℤ[ C₂ ]· u ≡ GroupStr.1g (snd C₂)
    first = ℤ/2-elim {A = λ u → pos 2 ℤ[ C₂ ]· u ≡ GroupStr.1g (snd C₂)} refl refl
    small : (v : fst S.D) → pos 2 ℤ[ S.D ]· v ≡ GroupStr.1g (snd S.D)
    small (u , v) = ≡-× (first u) (two v)
    exponent : (v : fst H) → pos 2 ℤ[ H ]· v ≡ 1π' 20
    exponent v = sym (retEq (fst split) (pos 2 ℤ[ H ]· v))
      ∙ cong (invEq (fst split)) (homPresℤ· (GroupEquiv→GroupHom split) v (pos 2)
        ∙ small (fst (fst split) v) ∙ sym (pres1 (snd split))) ∙ retEq (fst split) (1π' 20)

  projects : fst top root ≡ ν²
  projects = T.rec (Q.is-set _ _) (Sum.rec
    (λ h → Empty.rec (live (sym twice ∙ killed root h))) (λ h → h)) (At.two-classes 6 (fst top root))

  onto : isSurjective top
  onto x = T.rec T.squash₁ (Sum.rec
    (λ h → T.∣ X.1g , pres1 (snd top) ∙ sym h ∣₁)
    (λ h → T.∣ root , projects ∙ sym h ∣₁)) (At.two-classes 6 x)

private module Compare = Argument top D.scale killed

abstract
  extension : (x : fst Target) → fst top x ≡ ν² → pos 2 ℤ[ Target ]· x ≡ shift
  extension x p = Compare.transfer x root (p ∙ sym projects) ∙ twice

  nonsplit : (s : GroupHom (π'Gr 19 (S₊∙ 14)) Target) → ¬ (fst top (fst s ν²) ≡ ν²)
  nonsplit s p = live (sym (extension (fst s ν²) p)
    ∙ sym (homPresℤ· s ν² (pos 2)) ∙ cong (fst s) (At.exponent-two 6 ν²) ∙ pres1 (snd s))
