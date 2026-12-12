{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module OddTargets where

-- Use the unscaled Moore composite and projective obstruction themselves.
-- Their prescribed multiples agree with the markings on π₁₆(S⁹).
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.Equiv using (invEq; retEq)
open import Cubical.Data.Nat using (ℕ; _·_; _+_; suc; snotz)
open import Cubical.Data.Nat.Mod using (_mod_)
open import Cubical.Data.Int using (pos; pos+)
open import Cubical.Data.Fin.Base using (Fin)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.Algebra.Group.Base using (GroupStr; Group₀)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (GroupEquiv→GroupHom; invGroupEquiv)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; distrℤ·; rUnitℤ·)
open import StemThree.TwoPrimaryReadout using (multiply)
open import StemThree.BoundTransfers using (group-equiv-bound)
open import StemSeven.Projection using (G; Projection; SphereFibre)
open import StemSeven.Stable using (K; bridge; stabilize; comparison-path)
open import StemSeven.SixKernel using (E)
open import StemSeven.SixOdd using (module High)
open import StemSeven.StableTorsion using (module At)
open import StemSeven.FromThree using (S)
open import StemSeven.ProjectiveExtension using (module Sphere; obs)
open import StemSeven.ProjectiveFour using (Result)
import StemSeven.FixedThird as F
import StemSeven.PrimaryAssembly as Seven
import SuspensionSquare as Sq

private
  module H = GroupStr (snd G)
  module V = GroupStr (snd K)
  forward = GroupEquiv→GroupHom bridge

  abstract
    periodic : (A : Group₀) (x : fst A) (m k j : ℕ) →
      pos m ℤ[ A ]· x ≡ GroupStr.1g (snd A) → pos (k + j · m) ℤ[ A ]· x ≡ pos k ℤ[ A ]· x
    periodic A x m k j order = cong (_ℤ[ A ]· x) (pos+ k (j · m))
      ∙ distrℤ· A x (pos k) (pos (j · m))
      ∙ cong (GroupStr._·_ (snd A) _) (multiply A x j m
        ∙ cong (pos j ℤ[ A ]·_) order ∙ rUnitℤ· A (pos j)) ∙ GroupStr.·IdR (snd A) _

    three : (i : Fin 3) → ¬ fst i ≡ 0 → ¬ (fst i · 80) mod 3 ≡ 0
    three (0 , _) nz _ = nz refl
    three (1 , _) _ = snotz
    three (2 , _) _ = snotz
    three (suc (suc (suc _)) , ())

    five : (i : Fin 5) → ¬ fst i ≡ 0 → ¬ (fst i · 48) mod 5 ≡ 0
    five (0 , _) nz _ = nz refl
    five (1 , _) _ = snotz
    five (2 , _) _ = snotz
    five (3 , _) _ = snotz
    five (4 , _) _ = snotz
    five (suc (suc (suc (suc (suc _)))) , ())

moore : F.Pair → fst S
moore ((f , _) , y , _) = Sphere.value 8 (f ∘ fst y)

U : F.Pair → fst G
U r = fst E (moore r)

V₅ : Result → fst G
V₅ v = fst E (obs 4 (fst v))

abstract
  -- 5120 = 80 + 42 · 120. The equality already holds in π₁₀(S³).
  moore-low : (r : F.Pair) → Seven.α₃ ≡ pos 80 ℤ[ S ]· moore r
  moore-low r = Seven.Choice.evaluate r ∙ periodic S (moore r) 120 80 42 (Seven.period-120 _)

module On (h : Projection) (s : SphereFibre h) where
  module P = Sq.On h
  module C = Seven.FromProjection h s
  private
    bound = group-equiv-bound (invGroupEquiv (At.equivalence 9)) (C.stable-three Seven.james-nonzero)
    module Charts₃ = Seven.Mark.Charts C.kernel

  abstract
    compare : (k : ℕ) → fst forward (pos k ℤ[ G ]· P.x) ≡ pos k ℤ[ K ]· stabilize h
    compare k = homPresℤ· forward P.x (pos k) ∙ cong (pos k ℤ[ K ]·_) (comparison-path h)

    reflect : (k : ℕ) → pos k ℤ[ K ]· stabilize h ≡ V.1g → pos k ℤ[ G ]· P.x ≡ H.1g
    reflect k q = sym (retEq (fst bridge) _) ∙ cong (invEq (fst bridge))
      (compare k ∙ q ∙ sym (IsGroupHom.pres1 (snd forward))) ∙ retEq (fst bridge) _

    preserve : (k : ℕ) → pos k ℤ[ G ]· P.x ≡ H.1g → pos k ℤ[ K ]· stabilize h ≡ V.1g
    preserve k q = sym (compare k) ∙ cong (fst forward) q ∙ IsGroupHom.pres1 (snd forward)

  private
    abstract
      period : pos 240 ℤ[ G ]· P.x ≡ H.1g
      period = reflect 240 (C.period-240 _)

      at-three : fst (High.scale 9) (pos 80 ℤ[ G ]· P.x) ≡ H.1g
      at-three = sym (multiply G P.x 9 80) ∙ multiply G P.x 3 240
        ∙ cong (pos 3 ℤ[ G ]·_) period ∙ rUnitℤ· G (pos 3)

      at-five : fst (High.scale 5) (pos 48 ℤ[ G ]· P.x) ≡ H.1g
      at-five = sym (multiply G P.x 5 48) ∙ period

  module Three = P.Test 1 80 (High.scale 9) (Charts₃.high bound) at-three three
  module Five = P.Test 3 48 (High.scale 5) (C.five-high 0) at-five five

  abstract
    three-one : Three.C.marked ≡ fst E Seven.α₃
    three-one = Charts₃.high-one bound

    moore-mark : (r : F.Pair) → Three.C.marked ≡ pos 80 ℤ[ G ]· U r
    moore-mark r = three-one ∙ cong (fst E) (moore-low r)
      ∙ homPresℤ· E (moore r) (pos 80)

    projective-mark : (v : Result) → Five.C.marked ≡ pos 48 ℤ[ G ]· V₅ v
    projective-mark v = C.five-high-one 0 ∙ cong (fst E) (Seven.Five.agrees v)
      ∙ homPresℤ· E (obs 4 (fst v)) (pos 48)

  module Moore (r : F.Pair) = Three.Target (U r) (moore-mark r)
  module Projective (v : Result) = Five.Target (V₅ v) (projective-mark v)
