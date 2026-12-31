{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module EtaNineAction where

-- The image of η₉ in degree 19 and the kernel of its composite with η₁₀.

module Comparison where
  -- A null composite η₉[ι₁₀,ι₁₀] would force [ι₉,ι₉]η₁₇² = 0.
  open import Cubical.Foundations.Prelude
  open import Cubical.Foundations.Pointed
  open import Cubical.Foundations.GroupoidLaws using (rUnit)
  open import Cubical.Data.Sigma using (ΣPathP)
  open import Cubical.HITs.Sn using (S₊; S₊∙)
  open import Cubical.HITs.Sn.Multiplication using (_⌣S_)
  open import Cubical.HITs.Susp using (suspFun∙; suspFunComp)
  open import SuspensionSmash using (module On; even-swap)
  import SuspendedWhiteheadSquare

  private module For (q : S₊∙ 9 →∙ S₊∙ 8) where
    open SuspendedWhiteheadSquare.At q public using (module A; module B; Null)
    module H = On q using (natural; rise)
    w : S₊∙ 18 →∙ S₊∙ 16
    w = H.rise 7 ∘∙ H.rise 8
    left = suspFun∙ (fst (H.rise 7))
    right = suspFun∙ (fst (H.rise 8))

    abstract
      evaluate : (u v : S₊ 9) → fst w (u ⌣S v) ≡ fst q v ⌣S fst q u
      evaluate u v = cong (fst (H.rise 7))
        (H.natural 8 u v ∙ even-swap 9 8 36 refl refl u (fst q v))
        ∙ H.natural 7 (fst q v) u

      square : Null → B.W ∘∙ (left ∘∙ right) ≡ const∙ (S₊∙ 19) (S₊∙ 9)
      square z = cong (B.W ∘∙_) (sym (ΣPathP
          (suspFunComp (fst (H.rise 7)) (fst (H.rise 8)) , rUnit refl)))
        ∙ SuspendedWhiteheadSquare.At.reversed q z w evaluate

  open import Cubical.Foundations.Isomorphism using (Iso)
  open import Cubical.Data.Int.Base using (pos)
  open import Cubical.Data.Fin.Base using (Fin)
  open import Cubical.Relation.Nullary using (¬_)
  import Cubical.Data.Empty as Empty
  import Cubical.HITs.PropositionalTruncation as T
  import Cubical.HITs.SetTruncation as S
  open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom)
  open import Cubical.Algebra.Group.Base using (GroupStr)
  open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInKer)
  open import Cubical.Algebra.Group.Instances.IntMod using (ℤ/2-elim)
  open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
  open import LowProducts using (η; η·η; module ηη)
  open import JoinInterchange using (normalize-many)
  open import HopfLiftDesuspension using (suspend-composite-at)
  open import TenthSuspensions using (A; E₉; module Nine)
  open import TenthKernels using (module K₉; mark-nine)
  open import TenthDetection using (module Whitehead)
  import TenImage
  open S using (∣_∣₂)

  Y = A 9
  X = TenImage.A
  post = π'∘∙Hom 18 (η 6)
  W₁₀ = TenImage.W.square

  private
    module D = For (η 5) using (module A; left; right; square)
    module B = GroupStr (snd Y)
    abstract
      left : ηη.left 13 ≡ D.left
      left = sym (normalize-many 8 7 9 (η 5))

      right : ηη.right 13 ≡ D.right
      right = sym (normalize-many 8 7 10 (η 5))

      live : ¬ isInKer post W₁₀
      live t = T.rec Empty.isProp⊥ (λ z → Whitehead.nine-nonzero
        (mark-nine ∙ cong (fst Nine.Current.attaching)
          (sym (η·η 13) ∙ cong ∣_∣₂ (cong₂ _∘∙_ left right))
          ∙ cong ∣_∣₂ (D.square z))) (Iso.fun S.PathIdTrunc₀Iso
            (cong ∣_∣₂ (cong (_∘∙ D.A.W) (normalize-many 8 7 1 (η 5))) ∙ t))

      vanishes : isInKer E₉ (fst post W₁₀)
      vanishes = cong ∣_∣₂ (suspend-composite-at 9 18 (η 6) TenImage.W.w)
        ∙ cong (fst (π'∘∙Hom 19 (η 7))) TenImage.W.square-suspends-to-zero
        ∙ IsGroupHom.pres1 (snd (π'∘∙Hom 19 (η 7)))

  abstract
    whitehead : fst post W₁₀ ≡ K₉.u
    whitehead = T.rec (S.squash₂ _ _) (λ { (i , t) → decide i t })
      (transport (K₉.kernel _) vanishes)
      where
      decide : (i : Fin 2) → pos (fst i) ℤ[ Y ]· K₉.u ≡ fst post W₁₀ → fst post W₁₀ ≡ K₉.u
      decide = ℤ/2-elim {A = λ i → pos (fst i) ℤ[ Y ]· K₉.u ≡ fst post W₁₀ → fst post W₁₀ ≡ K₉.u}
        (λ p → Empty.rec (live (sym p))) (λ p → sym p ∙ B.·IdR _)

module Section where
  -- An involution in π₁₉(S⁹) has first coordinate 0 or 4 in C₈,
  -- arbitrary second coordinate, and zero C₃ coordinate. Preimage those
  -- two possible generators to [ι₁₀,ι₁₀] and E⁷μ₃ respectively.
  open import Cubical.Foundations.Prelude
  open import Cubical.Foundations.Equiv using (invEq; secEq)
  import Cubical.Data.Sum.Base as Sum
  open import Cubical.Data.Int.Base using (pos)
  open import Cubical.Data.Fin.Base using (Fin; fzero)
  open import Cubical.Data.Sigma using (≡-×)
  open import Cubical.Homotopy.HopfInvariant.HopfMap using (HopfMap)
  open import Cubical.Algebra.Group.Base using (GroupStr)
  open import Cubical.Algebra.Group.Morphisms
  open import Cubical.Algebra.Group.MorphismProperties
  open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
  open import ChosenCharts using (C)
  open import StemSeven.TorsionTransfer using (two)
  open import StemThree.TwoPrimaryReadout using (multiply)
  open import StemSeven.Cyclic120 using (module Chart)
  open import ThreeByThree using (send; Period)
  open import SuspensionComposition using (iterate; module Post)
  open import TenthComplete using (module Lower)
  open import TenthUnstable using (nineteen-nine; nine; μη₉)
  open import TenthDetection using (module Whitehead)
  open import NullHopf using (s₉)
  open Comparison public using (X; Y; post; W₁₀; whitehead)
  open import RimProjection using (complete)
  import LiftChartSection
  import TenthChoices
  import CyclicDyadic
  open IsGroupHom

  private
    module A = GroupStr (snd X)
    module B = GroupStr (snd Y)
    module Eight = CyclicDyadic.At 2 6 refl using (classify; middle)
    c = fst (LiftChartSection.recover complete)
    module M = TenthChoices.AtSeven.With (fst c) (fst (snd c)) (snd (snd c)) using (double)
    back = GroupEquiv→GroupHom (invGroupEquiv nineteen-nine)
    last : GroupHom Lower.P (C 3)
    last = (λ z → snd (snd z)) , makeIsGroupHom (λ _ _ → refl)

  μ₁₀ = fst (iterate 11 2 7) (fst c)

  abstract
    mu : fst post μ₁₀ ≡ μη₉
    mu = sym (Post.natural 11 2 1 HopfMap 7 (fst c)) ∙ M.double

  private
    Preimage : fst Y → Type₀
    Preimage x = Σ[ u ∈ fst X ] fst post u ≡ x
    a = pos 3 ℤ[ Y ]· s₉
    L : Fin 8 → Type₀
    L k = Preimage (pos (fst k) ℤ[ Y ]· a)

    abstract
      fourth : L Eight.middle
      fourth = W₁₀ , whitehead ∙ sym Whitehead.nine ∙ multiply Y s₉ 4 3

      no-three : (z : fst Lower.P) → Period 2 Lower.P z → fst last z ≡ fzero
      no-three z t = let x = fst last z in
        sym (snd (two 1) (C 3) x (Chart.period 2 _ idGroupEquiv x))
        ∙ cong (pos 2 ℤ[ C 3 ]·_) (send {n = 2} last z t) ∙ rUnitℤ· (C 3) _

    at : (z : fst Lower.P) → Period 2 Lower.P z → Preimage (fst (fst nineteen-nine) z)
    at z@(k , i , j) t = let u , p = first
      in u A.· (pos (fst i) ℤ[ X ]· μ₁₀) ,
         pres· (snd post) _ _ ∙ cong₂ B._·_ p
           (homPresℤ· post μ₁₀ (pos (fst i)) ∙ cong (pos (fst i) ℤ[ Y ]·_) mu ∙ sym (B.·IdR _))
         ∙ sym (nine k i fzero)
         ∙ cong (λ l → fst (fst nineteen-nine) (k , i , l)) (sym (no-three z t))
      where
      first : L k
      first = Sum.rec (λ p → subst L (sym p) (A.1g , pres1 (snd post)))
        (λ p → subst L (sym p) fourth)
        (Eight.classify k (sym (cong (GroupStr._·_ (snd (C 8)) k) (GroupStr.·IdR (snd (C 8)) k))
          ∙ cong fst t))

  section : (x : fst Y) → Period 2 Y x → Σ[ u ∈ fst X ] fst post u ≡ x
  section x t = let u , p = at (fst back x) (send {n = 2} back x t)
    in u , p ∙ secEq (fst nineteen-nine) x

module Square where
  -- The two η-actions agree on π₁₈(S¹⁰) already before stabilizing.
  -- Their Hopf coordinates are zero since they come from a finite group.
  -- After the next η, the two basis vectors vanish for different reasons.
  open import Cubical.Foundations.Prelude
  open import Cubical.Foundations.Pointed using (_∘∙_; ∘∙-assoc; constantPointed≡)
  open import Cubical.Foundations.Equiv using (invEq; secEq; retEq)
  open import Cubical.Data.Int using (pos; abs; ·lCancel)
  open import Cubical.Data.Nat using (snotz)
  open import Cubical.Data.Sigma using (≡-×)
  open import Cubical.HITs.Sn.Base using (S₊∙)
  open import Cubical.HITs.SetTruncation as S using (∣_∣₂)
  open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom)
  open import Cubical.Homotopy.Group.SuspensionMap using (suspMap)
  open import Cubical.Algebra.Group.Base using (GroupStr)
  open import Cubical.Algebra.Group.Morphisms
  open import Cubical.Algebra.Group.MorphismProperties
  open import Cubical.Algebra.Group.Properties using (module GroupTheory)
  open import Cubical.Algebra.Group.Instances.Int using (ℤGroup)
  open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; ℤ·≡·)
  open import StableStems.Range using (module Stem)
  open import StableStems.SeventhRange using () renaming (projection to σ)
  open import LowProducts using (η; η²; ν; η·η; η·η²; η·ν)
  open import MarkedSixth using (ν²)
  open import StemSeven.Cyclic120 using (module Chart)
  open import HopfLiftDesuspension using (suspend-composite-at)
  open import TenthKernels using (module K₉; mark-nine)
  open import TenthDetection using (module Whitehead)
  open Comparison public using (X; Y; post)
  open import ThreeByThree using (send; Period)
  import NullHopf
  import MuProduct
  import StemSeven.EtaPre as Pre
  import NineSpectrumEta as Product
  import NineSpectrumToda as Toda
  import NineWhitehead as W
  import EighthClassification as E
  import EightColumnMaps
  import TenImage as Ten
  open IsGroupHom

  Z = π'Gr 18 (S₊∙ 11)
  next = π'∘∙Hom 18 (η 7)

  private
    module G = GroupStr (snd Y)
    module B = GroupStr (snd W.W.G)
    module Bit = Chart 1 E.C₂ idGroupEquiv using (period)
    A = Stem.G 8 0
    e = Stem.step 8 0
    p = compGroupHom (GroupEquiv→GroupHom e) next
    q = MuProduct.Right.by-η (S₊∙ 10) 15
    h = compGroupHom q post

    abstract
      plane : (v : fst E.Klein) → Period 2 E.Klein v
      plane (i , j) = ≡-× (Bit.period i) (Bit.period j)

      two : (x : fst A) → Period 2 A x
      two x = subst (Period 2 A) (secEq (fst E.stable) x)
        (send {n = 2} (GroupEquiv→GroupHom E.stable) _ (plane (invEq (fst E.stable) x)))

      torsion : (f : GroupHom A X) (x : fst A) → Ten.half (fst f x) ≡ pos 0
      torsion f x = sym (cong fst (Ten.formula (fst f x))) ∙ ·lCancel (pos 2) (fst d x) (pos 0)
        (ℤ·≡· (pos 2) (fst d x) ∙ sym (homPresℤ· d x (pos 2))
          ∙ cong (fst d) (two x) ∙ pres1 (snd d)) (λ t → snotz (cong abs t))
        where
        d : GroupHom A ℤGroup
        d = compGroupHom (compGroupHom f (GroupEquiv→GroupHom Ten.chart))
          (fst , makeIsGroupHom (λ _ _ → refl))

      left : (x : fst A) → fst Ten.E₁₀ (fst p x) ≡ Product.left-η x
      left = S.elim (λ _ → S.isSetPathImplicit) λ g →
        cong ∣_∣₂ (suspend-composite-at 10 18 (η 7) (suspMap 17 g))

      right : (x : fst A) → fst Ten.E₁₀ (fst q x) ≡ Product.right-η x
      right = S.elim (λ _ → S.isSetPathImplicit) λ g →
        cong ∣_∣₂ (suspend-composite-at 17 18 g (η 15))

      same : (x : fst A) → fst p x ≡ fst q x
      same x = sym (retEq (fst Ten.chart) (fst p x)) ∙ cong (invEq (fst Ten.chart))
        (Ten.formula (fst p x) ∙ ≡-× (torsion p x ∙ sym (torsion q x))
          (left x ∙ Product.commute x ∙ sym (right x)) ∙ sym (Ten.formula (fst q x)))
        ∙ retEq (fst Ten.chart) (fst q x)

      cube : isInKer h E.ν̄
      cube = cong (fst post) Toda.ν̄η
        ∙ cong ∣_∣₂ (sym (∘∙-assoc (η 6) (ν 5) (Stem.suspend 6 ν² 5)))
        ∙ cong (S.map (_∘∙ Stem.suspend 6 ν² 5)) (η·ν 3)
        ∙ cong ∣_∣₂ (constantPointed≡ _ refl)

    pre = Pre.With.At.by (η² 12) (S₊∙ 9)
    p₉ = π'∘∙Hom 18 (σ 0)

    abstract
      one : fst pre W.L.ση ≡ K₉.u
      one = cong ∣_∣₂ (∘∙-assoc (σ 0) (η 13) (η² 13))
        ∙ cong (fst p₉) (η·η² 11)
        ∙ homPresℤ· p₉ ∣ ν 11 ∣₂ (pos 12)
        ∙ cong (pos 12 ℤ[ Y ]·_) (sym NullHopf.at-nine) ∙ Whitehead.nine

      relation : K₉.u ≡ K₉.u G.· G.inv (fst pre W.ησ)
      relation = mark-nine ∙ cong (fst pre) (sym W.square)
        ∙ pres· (snd pre) W.L.ση (B.inv W.ησ)
        ∙ cong₂ G._·_ one (presinv (snd pre) W.ησ)

      off : isInKer pre W.ησ
      off = sym (GroupTheory.invInv Y (fst pre W.ησ)) ∙ cong G.inv
        (GroupTheory.·CancelL Y K₉.u {G.inv (fst pre W.ησ)} {G.1g} (sym relation ∙ sym (G.·IdR K₉.u))) ∙ GroupTheory.inv1g Y

      sigma : isInKer h E.ση
      sigma = cong (fst post) (cong ∣_∣₂ (∘∙-assoc (σ 1) (η 14) (η 15))
        ∙ cong (S.map (σ 1 ∘∙_)) (η·η 13))
        ∙ cong ∣_∣₂ (sym (∘∙-assoc (η 6) (σ 1) (η² 13))) ∙ off

    f = compGroupHom (GroupEquiv→GroupHom E.stable) h
    zero : GroupHom E.Klein Y
    zero = (λ _ → G.1g) , makeIsGroupHom (λ _ _ → sym (G.·IdL _))

    abstract
      killed : (x : fst A) → isInKer h x
      killed x = cong (fst h) (sym (secEq (fst E.stable) x))
        ∙ EightColumnMaps.At.agree f zero (cong (fst h) E.first ∙ cube)
          (cong (fst h) E.second ∙ sigma) (invEq (fst E.stable) x)

  abstract
    vanishes : (z : fst Z) → isInKer (compGroupHom next post) z
    vanishes z = let x = invEq (fst e) z in
      cong (fst (compGroupHom next post)) (sym (secEq (fst e) z))
        ∙ cong (fst post) (same x) ∙ killed x

open Section public using (section)
open Square public using (vanishes)
