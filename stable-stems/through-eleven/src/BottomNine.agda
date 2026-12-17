{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module BottomNine where

-- For the first low James class b, η₉E⁷b vanishes on S⁹ itself.
-- Reflect the stable expression for E⁸b by one degree, move the two
-- η factors across σ, and use the two binary suspension kernels.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Unit using (tt)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.HITs.SetTruncation as ST using (∣_∣₂)
open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'∘∙Hom; 1π')
open import Cubical.Homotopy.Group.SuspensionMap using (suspMapπ'Hom)
open import Cubical.Homotopy.HopfInvariant.HopfMap using (HopfMap)
open import Cubical.Algebra.Group.Base using (GroupStr; Group₀)
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupHom; isInIm; isInKer)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import MuClassification using (Candidate; with-representative; module Charts)
open import StemThree.TwoPrimaryReadout using (multiply)
open import HopfLiftDesuspension using (suspend-composite-at)
open import TenthSuspensions using (A; E₉; E₁₀; module Nine; module Ten; kernel-nine; kernel-ten)
import TenthKernels as K
import NineGeometricKernel as Kernel
import MarkedNullHopf as Mark
import ThreeImage
open import StableStems.SeventhRange using () renaming (projection to σ)
open import StableStems.Range using (module Stem)
open import StableStems.Vanishing using (fourth-stem)
open import LowProducts using (η; ν; module Product; η³≡12ν)
open import SuspensionComposition using (iterate; module Post)
open import SplitKernel using (a₁; a₂)
open import UnstableClient using (thirteen-seven)
open import NineClassification using (stable; module Coordinates)
open import MuProduct using (ν³; σ·η²; cube-axis; sigma-axis; module Triple)
import EtaSigma
import NineKernel
import StemSeven.EtaPre
import FiveClassification as Five
import HopfCoordinates as Charts₉

open IsGroupHom
private
  module G = GroupStr (snd (Stem.G 9 0))
  module U = GroupStr (snd Five.A₄)
  E₃ = suspMapπ'Hom {A = S₊∙ 3} 11

  abstract
    on-four : (c : Candidate) → fst (fst (Five.at-four c)) a₂ ≡ fst E₃ Kernel.b
    on-four c = Charts.quaternionic t (0 , tt) ((1 , tt) , (0 , tt))
      ∙ UnstableClient.Q.formula 11 (fst (fst thirteen-seven) (0 , tt))
        (fst (fst (Charts.twelve-three t)) ((1 , tt) , (0 , tt)))
      ∙ cong₂ U._·_ (cong (fst (UnstableClient.Q.post 11))
        (pres1 (snd thirteen-seven)) ∙ pres1 (snd (UnstableClient.Q.post 11)))
        (cong (fst E₃) (Charts.mark t)) ∙ U.·IdL _
      where
      t : MuClassification.SplitCharts
      t = fst (with-representative c)

    marked : (c : Candidate) → fst (iterate 11 2 8) Kernel.b ≡ ν³ G.· σ·η²
    marked c = cong (fst (iterate 12 3 7)) (sym (on-four c))
      ∙ cong (fst NineKernel.stable) (sym (Charts₉.from-six c a₂))
      ∙ Coordinates.double c ((0 , tt) , a₂)
      ∙ pres· (snd (stable c)) a₁ a₂ ∙ cong₂ G._·_ (cube-axis c) (sigma-axis c)

  module L = GroupStr (snd NineKernel.A₉)
  module J = GroupStr (snd (π'Gr 18 (S₊∙ 10)))
  module V = GroupStr (snd (A 9))
  module Flip = Product 8 10 (η 7) (σ 2)
  module Std = Product 8 16 (σ 1) (η 14)
  left = π'∘∙Hom 18 (η 6)

  v₉ s₉ : fst NineKernel.A₉
  v₉ = ∣ ν 4 ∘∙ (ν 7 ∘∙ ν 10) ∣₂
  s₉ = ∣ σ 0 ∘∙ (η 13 ∘∙ η 14) ∣₂
  v₁₀ s₁₀ : π' 19 (S₊∙ 10)
  v₁₀ = ∣ ν 5 ∘∙ (ν 8 ∘∙ ν 11) ∣₂
  s₁₀ = ∣ σ 1 ∘∙ (η 14 ∘∙ η 15) ∣₂
  νσ : fst (A 9)
  νσ = ∣ ν 4 ∘∙ σ 3 ∣₂

  abstract
    reflect : (x y : fst NineKernel.A₉) → fst NineKernel.stable x ≡ fst NineKernel.stable y →
      fst NineKernel.E₉ x ≡ fst NineKernel.E₉ y
    reflect x y e = GroupTheory.·CancelR (π'Gr 18 (S₊∙ 10)) (J.inv (fst NineKernel.E₉ y))
      (cong (fst NineKernel.E₉ x J.·_) (sym (presinv (snd NineKernel.E₉) y))
        ∙ sym (pres· (snd NineKernel.E₉) x (L.inv y))
        ∙ NineKernel.reflect (x L.· L.inv y)
          (pres· (snd NineKernel.stable) x (L.inv y)
            ∙ cong₂ G._·_ e (presinv (snd NineKernel.stable) y)
            ∙ G.·InvR (fst NineKernel.stable y))
        ∙ sym (J.·InvR (fst NineKernel.E₉ y)))

    first-step : fst NineKernel.E₉ (v₉ L.· s₉) ≡ v₁₀ J.· s₁₀
    first-step = pres· (snd NineKernel.E₉) v₉ s₉ ∙ cong₂ J._·_
      (cong ∣_∣₂ (suspend-composite-at 11 17 (ν 4) (ν 7 ∘∙ ν 10)
        ∙ cong (ν 5 ∘∙_) (suspend-composite-at 14 17 (ν 7) (ν 10))))
      (cong ∣_∣₂ (suspend-composite-at 15 17 (σ 0) (η 13 ∘∙ η 14)
        ∙ cong (σ 1 ∘∙_) (suspend-composite-at 16 17 (η 13) (η 14))))

    second-step : fst NineKernel.E₁₀ (v₁₀ J.· s₁₀) ≡ ν³ G.· σ·η²
    second-step = pres· (snd NineKernel.E₁₀) v₁₀ s₁₀ ∙ cong₂ G._·_
      (cong ∣_∣₂ (suspend-composite-at 12 18 (ν 5) (ν 8 ∘∙ ν 11)
        ∙ cong (ν 6 ∘∙_) (suspend-composite-at 15 18 (ν 8) (ν 11))))
      (cong ∣_∣₂ (suspend-composite-at 16 18 (σ 1) (η 14 ∘∙ η 15)
        ∙ cong (σ 2 ∘∙_) (suspend-composite-at 17 18 (η 14) (η 15))))

    decompose : fst (iterate 11 2 7) Kernel.b ≡ v₁₀ J.· s₁₀
    decompose = reflect (fst (iterate 11 2 6) Kernel.b) (v₉ L.· s₉)
      (T.rec (G.is-set _ _) marked MuClassification.exists
        ∙ sym second-step ∙ sym (cong (fst NineKernel.E₁₀) first-step)) ∙ first-step

    cube-zero : fst left v₁₀ ≡ V.1g
    cube-zero = cong ∣_∣₂ (sym (∘∙-assoc (η 6) (ν 5) (ν 8 ∘∙ ν 11)))
      ∙ cong (ST.map (_∘∙ (ν 8 ∘∙ ν 11)))
        (isContr→isProp (fourth-stem 3) ∣ η 6 ∘∙ ν 5 ∣₂ (1π' 13))
      ∙ cong ∣_∣₂ (constantPointed≡ _ refl)

    swap₁ : ∣ η 7 ∘∙ σ 2 ∣₂ ≡ ∣ σ 1 ∘∙ η 14 ∣₂
    swap₁ = EtaSigma.commute

    swap₂ : ∣ η 8 ∘∙ σ 3 ∣₂ ≡ ∣ σ 2 ∘∙ η 15 ∣₂
    swap₂ = Flip.image EtaSigma.commute 1 ∙ sym (Std.stabilize 1)

    cube : ∣ (η 6 ∘∙ η 7) ∘∙ η 8 ∣₂ ≡ pos 12 ℤ[ Stem.G 3 4 ]· ∣ ν 4 ∣₂
    cube = Triple.suspend 4 5 6 7 (η 2) (η 3) (η 4) (ν 0) (pos 12)
      (cong ∣_∣₂ (∘∙-assoc (η 2) (η 3) (η 4)) ∙ η³≡12ν) 4

    slide : fst left s₁₀ ≡ ∣ ((η 6 ∘∙ η 7) ∘∙ η 8) ∘∙ σ 3 ∣₂
    slide = cong (fst left) (cong ∣_∣₂ (sym (∘∙-assoc (σ 1) (η 14) (η 15)))
        ∙ cong (ST.map (_∘∙ η 15)) (sym swap₁)
        ∙ cong ∣_∣₂ (∘∙-assoc (η 7) (σ 2) (η 15))
        ∙ cong (ST.map (η 7 ∘∙_)) (sym swap₂))
      ∙ cong ∣_∣₂ (sym (∘∙-assoc (η 6) (η 7) (η 8 ∘∙ σ 3))
        ∙ sym (∘∙-assoc (η 6 ∘∙ η 7) (η 8) (σ 3)))

    twelve : fst left s₁₀ ≡ pos 12 ℤ[ A 9 ]· νσ
    twelve = slide ∙ cong (fst pre) cube ∙ homPresℤ· pre ∣ ν 4 ∣₂ (pos 12)
      where
      pre : GroupHom (Stem.G 3 4) (A 9)
      pre = StemSeven.EtaPre.With.At.by (σ 2) (S₊∙ 9)

    double : {D G : Group₀} (f : GroupHom D G)
      (period : (d : fst D) → pos 2 ℤ[ D ]· d ≡ GroupStr.1g (snd D))
      (x : fst G) → isInIm f x → pos 2 ℤ[ G ]· x ≡ GroupStr.1g (snd G)
    double {G = G} f period x = T.rec (GroupStr.is-set (snd G) _ _)
      (λ { (d , r) → cong (pos 2 ℤ[ G ]·_) (sym r)
        ∙ sym (homPresℤ· f d (pos 2)) ∙ cong (fst f) (period d) ∙ pres1 (snd f) })

    up : isInKer E₁₀ (fst E₉ νσ)
    up = cong (fst E₁₀) (cong ∣_∣₂ (suspend-composite-at 11 18 (ν 4) (σ 3)))
      ∙ cong ∣_∣₂ (suspend-composite-at 12 19 (ν 5) (σ 4)) ∙ Mark.opposite

    four : pos 4 ℤ[ A 9 ]· νσ ≡ V.1g
    four = multiply (A 9) νσ 2 2 ∙ double Nine.Current.attaching K.K₉.C.period (pos 2 ℤ[ A 9 ]· νσ)
      (transport (kernel-nine (pos 2 ℤ[ A 9 ]· νσ))
        (homPresℤ· E₉ νσ (pos 2) ∙ double Ten.Current.attaching K.K₁₀.C.period
          (fst E₉ νσ) (transport (kernel-ten (fst E₉ νσ)) up)))

abstract
  -- Express E⁷b in π₁₉(S¹⁰) before applying η₉.
  seventh-suspension-of-b : fst (iterate 11 2 7) Kernel.b ≡
    ∣ ν 5 ∘∙ (ν 8 ∘∙ ν 11) ∣₂ J.· ∣ σ 1 ∘∙ (η 14 ∘∙ η 15) ∣₂
  seventh-suspension-of-b = decompose

  -- Both binary kernels are used to bound the order of ν₉σ₁₂.
  four-times-νσ : pos 4 ℤ[ A 9 ]· ∣ ν 4 ∘∙ σ 3 ∣₂ ≡ 1π' 19
  four-times-νσ = four

  zero : fst (iterate 12 2 6) (fst ThreeImage.bottom Kernel.b) ≡ 1π' 19
  zero = Post.natural 11 2 1 HopfMap 7 Kernel.b ∙ cong (fst left) decompose
    ∙ pres· (snd left) v₁₀ s₁₀ ∙ cong₂ V._·_ cube-zero twelve ∙ V.·IdL _
    ∙ multiply (A 9) νσ 3 4 ∙ cong (pos 3 ℤ[ A 9 ]·_) four ∙ rUnitℤ· (A 9) (pos 3)
