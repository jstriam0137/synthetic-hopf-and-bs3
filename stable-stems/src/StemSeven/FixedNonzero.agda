{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StemSeven.FixedNonzero where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.Int.Base using (pos)
import Cubical.HITs.PropositionalTruncation as T
open import StemThree.TwoPrimaryReadout using (multiply)
import StemSeven.TorsionTransfer as TT

private
  module ThirdBottom where
    -- Four times any class of π₆(S³) is a multiple of the specific
    -- projective obstruction. Multiplication by eight distinguishes
    -- its three-torsion subgroup after double suspension.
    open import Cubical.Foundations.Equiv using (_≃_; invEq; secEq)
    open import Cubical.Data.Fin.Base using (Fin)
    open import Cubical.Homotopy.Group.Base using (π'-comm)
    open import Cubical.Algebra.Group.MorphismProperties using (isInjective→isMono)
    open import Cubical.Algebra.Group.Subgroup using (kerGroup≡)
    open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
    open import StemThree.FiniteFamilyBound using (Bound; ImageBound)
    open import StemSeven.DoubleThree using (A; G; double; injective)
    open import StemSeven.TripleSix using (twelve)
    open import StemSeven.ThirdWitness using (element; period; nonzero)
    import StemSeven.ThirdChart as C

    private
      module K = TT.Torsion A (π'-comm 4) 3
      module M = C.On.Inside A element period nonzero K.scale period
      Test = ImageBound 3 (pos 8 ℤ[ G ]·_)

      abstract
        small : Test → Bound 3 (fst K.group)
        small b l f = T.map (λ { (label , q) → label , λ i j p → kerGroup≡ K.scale
          (sym (snd (TT.eight 1) A (fst (f i)) (snd (f i)))
            ∙ cong (pos (fst (TT.eight 1)) ℤ[ A ]·_) (isInjective→isMono double injective
              (homPresℤ· double (fst (f i)) (pos 8) ∙ q i j p
               ∙ sym (homPresℤ· double (fst (f j)) (pos 8))))
            ∙ snd (TT.eight 1) A (fst (f j)) (snd (f j))) })
          (b l (fst double ∘ fst ∘ f))

    abstract
      multiple : ImageBound 3 (pos 8 ℤ[ G ]·_) → (x : fst A) →
        Σ[ m ∈ ℕ ] pos 4 ℤ[ A ]· x ≡ pos m ℤ[ A ]· element
      multiple b x = fst (invEq e y) , sym (cong fst (secEq e y))
        where
        y : fst K.group
        y = pos 4 ℤ[ A ]· x , sym (multiply A x 3 4) ∙ twelve x
        e : Fin 3 ≃ fst K.group
        e = fst (M.chart (small b))

-- Transfer nonvanishing from an arbitrary detected map on the Moore
-- pair to the chosen extension of the low projective obstruction.
open import Cubical.Foundations.Pointed
open import Cubical.Data.Empty using (isProp⊥)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.HITs.Sn using (S₊∙)
import Cubical.HITs.Pushout as P
open import Cubical.Homotopy.Group.Base using (π'-comm; 1π')
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import StemThree.FiniteFamilyBound using (ImageBound)
open import StemSeven.ProjectiveExtension using (L; module Sphere)
open import StemSeven.FromThree using (S)
open import StemSeven.JamesFibre using (Map; Chart)
open import StemSeven.JamesThirdStem using (EtaOnto)
open import StemSeven.StableSplit using (Period)
open import StemSeven.ThirdExtension using (d3)
open import StemSeven.FixedThird
open import StemSeven.FixedDetection using (Hit; hits)
open import StemSeven.ConeAgreement using (relation)
open ThirdBottom using (multiple)
import StemSeven.DoubleThree as D
import StemSeven.ThirdWitness

private
  module Algebra (A : Group₀) (comm : TT.Comm A) (period : Period A 15360) where
    module H = GroupStr (snd A)
    act : ℕ → fst A → fst A
    act n = pos n ℤ[ A ]·_
    times = TT.Torsion.scale A comm
    abstract
      compare : (x y : fst A) (m : ℕ) →
        act 2 (act 4 x) ≡ act 2 (act m y) → act 5120 y ≡ H.1g → act 5120 x ≡ H.1g
      compare x y m p kill = sym (snd (TT.inverse 3 8 2 5 refl) A (act 5120 x)
        (sym (multiply A x 3 5120) ∙ period x))
        ∙ cong (act 2) (sym (homPresℤ· (times 5120) x (pos 8))
          ∙ cong (act 5120) (multiply A x 2 4 ∙ p)
          ∙ homPresℤ· (times 5120) (act m y) (pos 2)
          ∙ cong (act 2) (homPresℤ· (times 5120) y (pos m)
            ∙ cong (act m) kill ∙ rUnitℤ· A (pos m))
          ∙ rUnitℤ· A (pos 2))
        ∙ rUnitℤ· A (pos 2)

Third = ImageBound 3 (pos 8 ℤ[ D.G ]·_)

module For (q : Map) (s : Chart q) (eta : EtaOnto) (b : Third) (p : Period S 15360) where
  open On q s eta
  private
    compare = Algebra.compare S (π'-comm 8 {A = S₊∙ 3}) p
    abstract
      transfer : (r : Pair) → Hit (snd r) → ¬ value r ≡ 1π' 10
      transfer ((f , a) , y , e) (g , nz) kill =
        nz (compare (Sphere.value 8 (g ∘ fst y)) (Sphere.value 8 (f ∘ fst y)) (fst k)
          (relation eta (fst d3) g f 4 (fst k)
            (snd k ∙ cong (pos (fst k) ℤ[ D.A ]·_) (sym a)) (fst y)) kill)
        where
        k : Σ[ m ∈ ℕ ] pos 4 ℤ[ D.A ]· Sphere.value 4 (g ∘ P.inr) ≡
          pos m ℤ[ D.A ]· StemSeven.ThirdWitness.element
        k = multiple b (Sphere.value 4 (g ∘ P.inr))

  abstract
    nonzero : ¬ element ≡ 1π' 10
    nonzero kill = T.rec isProp⊥ (λ r → T.rec isProp⊥
      (λ h → transfer r h (sym (evaluate r) ∙ kill)) (hits (snd r))) exists
