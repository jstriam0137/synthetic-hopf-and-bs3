{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module TwentySixthSuspension where

-- The image of E₆ has order twelve. Only the short binary
-- coordinate and the suspended ternary coordinate survive.

private module InteriorPairImage where
  -- An image chart for a homomorphism on a five-factor product.
  -- Keep the second and fourth factors, provided their pair maps
  -- injectively and the three omitted generators go to zero.
  open import Cubical.Foundations.Prelude hiding (lift)
  open import Cubical.Foundations.Equiv using (invEq; secEq; retEq)
  open import Cubical.Data.Nat.Base using (ℕ; suc)
  open import Cubical.Data.Sigma using (Σ≡Prop; ≡-×)
  open import Cubical.Data.Fin.Base using (fone; fzero)
  import Cubical.HITs.PropositionalTruncation as T
  open import Cubical.Algebra.Group.Base using (GroupStr; Group₀)
  open import Cubical.Algebra.Group.Morphisms
  open import Cubical.Algebra.Group.MorphismProperties
  open import Cubical.Algebra.Group.Subgroup using (imGroup; kerGroup)
  open import ChosenCharts using (C; _⊕_)
  import TwoCyclicMarks
  open IsGroupHom

  module At (a c e : ℕ) {U V G H : Group₀} where
    private
      module L = TwoCyclicMarks.Cyclic (suc a)
      module R = TwoCyclicMarks.Pair (suc c) (suc e)
      module A = GroupStr (snd L.group)
      module B = GroupStr (snd U)
      module D = GroupStr (snd (C (suc (suc c))))
      module E = GroupStr (snd V)
      module F = GroupStr (snd (C (suc (suc e))))
      module J = GroupStr (snd H)

    Model = (L.group ⊕ U) ⊕ (C (suc (suc c)) ⊕ (V ⊕ C (suc (suc e))))
    Pair = U ⊕ V
    select : fst Model → fst Pair
    select ((_ , b) , _ , d , _) = b , d

    include : GroupHom Pair Model
    fst include (b , d) = (A.1g , b) , D.1g , d , F.1g
    snd include = makeIsGroupHom λ x y → ≡-× (≡-× (sym (A.·IdR _)) refl)
      (≡-× (sym (D.·IdR _)) (≡-× refl (sym (F.·IdR _))))

    Complement = L.group ⊕ R.P
    pick : fst Model → fst Complement
    pick ((x , _) , w , _ , r) = x , w , r

    omit : GroupHom Complement Model
    fst omit (x , w , r) = (x , B.1g) , w , E.1g , r
    snd omit = makeIsGroupHom λ x y → ≡-× (≡-× refl (sym (B.·IdR _)))
      (≡-× refl (≡-× (sym (E.·IdR _)) refl))

    private
      i : GroupHom L.group Model
      fst i x = (x , B.1g) , D.1g , E.1g , F.1g
      snd i = makeIsGroupHom λ x y → ≡-× (≡-× refl (sym (B.·IdR _)))
        (≡-× (sym (D.·IdR _)) (≡-× (sym (E.·IdR _)) (sym (F.·IdR _))))
      j : GroupHom R.P Model
      fst j (x , y) = (A.1g , B.1g) , x , E.1g , y
      snd j = makeIsGroupHom λ x y → ≡-× (≡-× (sym (A.·IdR _)) (sym (B.·IdR _)))
        (≡-× refl (≡-× (sym (E.·IdR _)) refl))
      module S = GroupStr (snd Model)

    module For (q : GroupEquiv Model G) (f : GroupHom G H) where
      read = compGroupHom (GroupEquiv→GroupHom q) f
      column = compGroupHom include read
      private
        one = compGroupHom i read
        both = compGroupHom j read

      module Given (first : isInKer one L.C.generator)
        (middle : isInKer both R.left) (last : isInKer both R.right)
        (independent : isInjective column) where
        private
          abstract
            drop : (z : fst Model) → fst read z ≡ fst column (select z)
            drop z@((x , y) , w , t , r) =
              let l = fst i x
                  m = fst j (w , r)
                  n = fst include (y , t)
                  p : l S.· (m S.· n) ≡ z
                  p = ≡-× (≡-× (cong (x A.·_) (A.·IdR _) ∙ A.·IdR _)
                               (cong (B.1g B.·_) (B.·IdL _) ∙ B.·IdL _))
                    (≡-× (cong (D.1g D.·_) (D.·IdR _) ∙ D.·IdL _)
                      (≡-× (cong (E.1g E.·_) (E.·IdL _) ∙ E.·IdL _)
                           (cong (F.1g F.·_) (F.·IdR _) ∙ F.·IdL _)))
              in cong (fst read) (sym p) ∙ pres· (snd read) l (m S.· n)
                ∙ cong₂ J._·_ (L.agree one trivGroupHom first x)
                  (pres· (snd read) m n ∙ cong (J._· fst read n)
                    (R.agree both trivGroupHom middle last (w , r)) ∙ J.·IdL _)
                ∙ J.·IdL _

          lift : GroupHom Pair (imGroup f)
          fst lift u = fst column u , T.∣ fst (fst q) (fst include u) , refl ∣₁
          snd lift = makeIsGroupHom λ x y → Σ≡Prop (λ _ → T.squash₁) (pres· (snd column) x y)

          abstract
            mono : isInjective lift
            mono y p = independent y (cong fst p)

            onto : isSurjective lift
            onto (z , h) = T.map (λ { (v , t) → select (invEq (fst q) v) ,
              Σ≡Prop (λ _ → T.squash₁) (sym (drop (invEq (fst q) v))
                ∙ cong (fst f) (secEq (fst q) v) ∙ t) }) h

        chart : GroupEquiv Pair (imGroup f)
        chart = BijectionIsoToGroupEquiv (bijIso lift mono onto)

        abstract
          formula : (z : fst Model) →
            fst f (fst (fst q) z) ≡ fst (fst (fst chart) (select z))
          formula = drop

        private
          whole = compGroupHom omit (GroupEquiv→GroupHom q)
          lift₀ : GroupHom Complement (kerGroup f)
          fst lift₀ x = fst whole x , drop (fst omit x) ∙ pres1 (snd column)
          snd lift₀ = makeIsGroupHom λ x y → Σ≡Prop (λ _ → J.is-set _ _) (pres· (snd whole) x y)

          abstract
            mono₀ : isInjective lift₀
            mono₀ z p = cong pick (sym (retEq (fst q) (fst omit z))
              ∙ cong (invEq (fst q)) (cong fst p ∙ sym (pres1 (snd q)))
              ∙ retEq (fst q) S.1g)

            restore : (z : fst Model) → select z ≡ GroupStr.1g (snd Pair) → fst omit (pick z) ≡ z
            restore ((x , b) , w , d , r) h = ≡-× (≡-× refl (sym (cong fst h)))
              (≡-× refl (≡-× (sym (cong snd h)) refl))

            onto₀ : isSurjective lift₀
            onto₀ (v , t) =
              let z = invEq (fst q) v
                  h = independent (select z) (sym (drop z) ∙ cong (fst f) (secEq (fst q) v) ∙ t)
              in T.∣ pick z , Σ≡Prop (λ _ → J.is-set _ _)
                (cong (fst (fst q)) (restore z h) ∙ secEq (fst q) v) ∣₁

        kernel : GroupEquiv Complement (kerGroup f)
        kernel = BijectionIsoToGroupEquiv (bijIso lift₀ mono₀ onto₀)

        kernel-β : (z : fst Complement) → fst (fst (fst kernel) z) ≡ fst (fst q) (fst omit z)
        kernel-β z = refl

  -- Lift a calculation on the first factor to the direct product
  -- by specifying the image of the extra cyclic generator.
  module Through (p : ℕ) {U V L R G H : Group₀}
    (a : GroupEquiv (U ⊕ C (suc p)) G)
    (b : GroupEquiv (V ⊕ (L ⊕ (C (suc p) ⊕ R))) H)
    (f : GroupHom G H) (g : fst U → fst V) where

    private
      module A = GroupStr (snd U)
      module B = GroupStr (snd V)
      module D = GroupStr (snd L)
      module E = GroupStr (snd R)
      module Y = GroupStr (snd H)
      module P = TwoCyclicMarks.Cyclic p
      module Z = GroupStr (snd P.group)
      i : GroupHom P.group (U ⊕ P.group)
      fst i t = A.1g , t
      snd i = makeIsGroupHom λ x y → ≡-× (sym (A.·IdR _)) refl
      j : GroupHom P.group (V ⊕ (L ⊕ (P.group ⊕ R)))
      fst j t = B.1g , D.1g , t , E.1g
      snd j = makeIsGroupHom λ x y → ≡-× (sym (B.·IdR _))
        (≡-× (sym (D.·IdR _)) (≡-× refl (sym (E.·IdR _))))
      h = compGroupHom (GroupEquiv→GroupHom a) f
      k = GroupEquiv→GroupHom b

    abstract
      append : ((u : fst U) → fst h (u , Z.1g) ≡ fst k (g u , D.1g , Z.1g , E.1g)) →
        fst h (fst i P.C.generator) ≡ fst k (fst j P.C.generator) →
        (u : fst U) (t : fst P.group) → fst h (u , t) ≡ fst k (g u , D.1g , t , E.1g)
      append line extra u t =
        cong (fst h) (sym (≡-× (A.·IdR _) (Z.·IdL _)))
        ∙ pres· (snd h) (u , Z.1g) (fst i t)
        ∙ cong₂ Y._·_ (line u)
          (P.agree (compGroupHom i h) (compGroupHom j k) extra t)
        ∙ sym (pres· (snd k) (g u , D.1g , Z.1g , E.1g) (fst j t))
        ∙ cong (fst k) (≡-× (B.·IdR _) (≡-× (D.·IdR _) (≡-× (Z.·IdL _) (E.·IdR _))))

private module SixthSuspendedAxis where
  -- Since π₁₂(S⁷) is zero, every suspended entry on the
  -- commutator axis for the sixth sphere dies under E₆.

  open import Cubical.Foundations.Prelude

  private module LoopProductSuspension where
    -- For a splitting through a product X × ΩΣB, the second axis
    -- on suspended classes is precomposition of its bottom element.
    -- A vanishing suspension there suffices on the entire image of E.
    open import Cubical.Foundations.Pointed
    open import Cubical.Foundations.GroupoidLaws using (rUnit)
    open import Cubical.Foundations.Equiv using (invEq; retEq)
    open import Cubical.Foundations.Isomorphism using (Iso)
    open import Cubical.Foundations.Pointed.Homogeneous using (isHomogeneousPath; →∙Homogeneous≡)
    open import Cubical.Data.Nat.Base using (ℕ; suc)
    open import Cubical.Data.Sigma using (ΣPathP)
    open import Cubical.HITs.Sn.Base using (S₊∙)
    open import Cubical.HITs.Susp using (north; south; merid; Susp∙; toSuspPointed)
    import Cubical.HITs.SetTruncation as ST
    open import Cubical.Homotopy.Loopspace using (Ω)
    open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom; π'Iso; 1π')
    open import Cubical.Homotopy.Group.SuspensionMap using (suspMapπ'Hom; suspMap; botᵣIso; bot□)
    open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInKer)
    open import Cubical.Algebra.Group.MorphismProperties using (compGroupEquiv; GroupIso→GroupEquiv)
    open import SevenFibreHopf using (module Adj)
    open import HopfLiftDesuspension using (suspend-composite-at)
    import StemSeven.EtaPre as P
    import ProductInclusion
    open ST using (∣_∣₂)

    module At {X U W : Pointed₀} (b : ℕ) (let B = S₊∙ (suc b))
      (j : U ≃∙ Ω (Susp∙ (typ B))) (l : W ≃∙ Ω (Susp∙ (typ X)))
      (f : (X ×∙ U) →∙ W) where
      private
        i : U →∙ (X ×∙ U)
        i = (λ z → pt X , z) , refl
        letter = ≃∙map (invEquiv∙ j) ∘∙ toSuspPointed B
        entry = ≃∙map l ∘∙ (f ∘∙ (i ∘∙ letter))

      bottom = Iso.fun (botᵣIso {A = X} (suc b)) entry
      next = suspMapπ'Hom {A = Susp∙ (typ X)} (suc b)

      module In (n : ℕ) where
        module L = ProductInclusion.At X U n
        second = compGroupEquiv (π'Iso n j) (GroupIso→GroupEquiv (Adj.adj B n))
        first = compGroupEquiv (π'Iso n l) (GroupIso→GroupEquiv (Adj.adj X n))
        axis : fst (π'Gr (suc n) (Susp∙ (typ B))) → fst (π'Gr (suc n) (Susp∙ (typ X)))
        axis x = fst (fst first) (fst (π'∘∙Hom n f)
          (fst (fst L.pairing) (1π' _ , invEq (fst second) x)))
        E = suspMapπ'Hom {A = B} n
        F = suspMapπ'Hom {A = Susp∙ (typ X)} (suc n)
        private
          abstract
            section : (g : S₊∙ (suc n) →∙ B) →
              invEq (fst second) ∣ suspMap n g ∣₂ ≡ ∣ letter ∘∙ g ∣₂
            section g = cong (invEq (fst second)) (cong ∣_∣₂ (bot□ n g)
              ∙ cong (fst (Adj.up B n)) (cong ∣_∣₂
                (→∙Homogeneous≡ (isHomogeneousPath _ _) (funExt λ x →
                  sym (Cubical.Foundations.Equiv.secEq (fst j) (fst (toSuspPointed B) (fst g x)))))))
              ∙ retEq (fst second) _

            include : (g : S₊∙ (suc n) →∙ U) →
              fst (fst L.pairing) (1π' _ , ∣ g ∣₂) ≡ ∣ i ∘∙ g ∣₂
            include g = cong ∣_∣₂ (ΣPathP (refl , rUnit (λ t → pt X , snd g t)))

            adj : (g : S₊∙ (suc n) →∙ B) →
              bottom ∘∙ suspMap n g ≡ Iso.fun (botᵣIso {A = X} (suc n)) (entry ∘∙ g)
            adj g = cong (bottom ∘∙_) (sym (P.With.to-normal g))
              ∙ ΣPathP (funExt (λ { north → refl ; south → refl ; (merid x i) → refl }) , sym (rUnit refl))

        abstract
          formula : (g : S₊∙ (suc n) →∙ B) →
            axis ∣ suspMap n g ∣₂ ≡ ∣ bottom ∘∙ suspMap n g ∣₂
          formula g = cong (λ z → fst (fst first) (fst (π'∘∙Hom n f) z))
            (cong (λ u → fst (fst L.pairing) (1π' _ , u)) (section g) ∙ include (letter ∘∙ g))
            ∙ cong (fst (Adj.up X n)) (cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousPath _ _) refl))
            ∙ cong ∣_∣₂ (sym (adj g))

          zero : isInKer next ∣ bottom ∣₂ → (x : fst (π'Gr n B)) →
            isInKer F (axis (fst E x))
          zero k = ST.elim (λ _ → ST.isSetPathImplicit) λ g →
            cong (fst F) (formula g)
            ∙ cong ∣_∣₂ (suspend-composite-at (suc b) (suc n) bottom (suspMap n g))
            ∙ cong (ST.map (_∘∙ suspMap (suc n) (suspMap n g))) k
            ∙ cong ∣_∣₂ (constantPointed≡ _ refl)

  open import Cubical.HITs.Sn using (S₊∙; sphereConnected)
  open import Cubical.Homotopy.Connected using (isConnectedSubtr')
  open import Cubical.Homotopy.Group.Base using (π'; 1π')
  open import Cubical.Homotopy.Group.SuspensionMap using (suspMapπ'Hom)
  open import Cubical.Algebra.Group.Morphisms using (isInKer)
  open import StemSeven.TorsionTransfer using (inverse)
  import Cubical.HITs.James.LoopSuspEquiv as JL
  import OddJamesSuspension
  import JamesCommutator
  import OddJamesTransfer

  private
    u = inverse 3 2 2 1 refl
    module A = JamesCommutator.On 2
    module J = OddJamesTransfer.On 1 3 u
    module Column = OddJamesSuspension.At 1 3 u 19
    module M = LoopProductSuspension.At 9
      (JL.J≃∙ΩΣ A.B (isConnectedSubtr' 9 2 (sphereConnected 10)))
      (JL.J≃∙ΩΣ A.X A.c) J.f
    E₆ = suspMapπ'Hom {A = S₊∙ 6} 25
    E₁₀ = suspMapπ'Hom {A = S₊∙ 10} 24

  abstract
    killed : isContr (π' 12 (S₊∙ 7)) → (x : π' 25 (S₊∙ 10)) →
      isInKer E₆ (fst Column.axis (fst E₁₀ x))
    killed c = M.In.zero 24 (isContr→isProp c _ _)

private module TwelveImagePair where
  -- A pair C₄ × C₃ embeds if the first image has order four
  -- and the second is nonzero. The two tests work in any group.
  open import Cubical.Foundations.Prelude
  open import Cubical.Data.Nat.Base using (ℕ)
  open import Cubical.Data.Int.Base using (pos)
  open import Cubical.Data.Sigma using (≡-×)
  open import Cubical.Data.Fin.Base using (fone; fzero)
  import Cubical.Data.Empty as Empty
  open import Cubical.Relation.Nullary using (¬_)
  open import Cubical.Algebra.Group.Base using (GroupStr; Group₀)
  open import Cubical.Algebra.Group.Morphisms
  open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
  open import ChosenCharts using (C; _⊕_)
  open import PeriodCharts using (period)
  open import ThreeByThree using (Period)

  Pair = C 4 ⊕ C 3
  u v : fst Pair
  u = fone , fzero
  v = fzero , fone

  module Along {H : Group₀} (f : GroupHom Pair H)
    (four : ¬ Period 2 H (fst f u)) (three : ¬ isInKer f v) where
    private
      abstract
        times : (x : fst Pair) → isInKer f x → (n : ℕ) {y : fst Pair} →
          pos n ℤ[ Pair ]· x ≡ y → isInKer f y
        times x p n e = cong (fst f) (sym e) ∙ homPresℤ· f x (pos n)
          ∙ cong (pos n ℤ[ H ]·_) p ∙ rUnitℤ· H (pos n)

        bit : ¬ isInKer f (pos 2 ℤ[ Pair ]· u)
        bit p = four (sym (homPresℤ· f u (pos 2)) ∙ p)

    abstract
      mono : isInjective f
      mono ((0 , _) , (0 , _)) h = refl
      mono z@((1 , _) , (0 , _)) h = Empty.rec (bit (times z h 2 refl))
      mono z@((2 , _) , (0 , _)) h = Empty.rec (bit h)
      mono z@((3 , _) , (0 , _)) h = Empty.rec (bit (times z h 2 refl))
      mono ((4 , ()) , (0 , _)) h
      mono z@(x , (1 , _)) h = Empty.rec (three (times z h 4 (≡-× (period 3 1 x) refl)))
      mono z@(x , (2 , _)) h = Empty.rec (three (times z h 8 (≡-× (period 3 2 x) refl)))
      mono (_ , (3 , ())) h

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (invEq; retEq)
open import Cubical.Data.Nat using (snotz)
open import Cubical.Data.Fin.Base using (fone; fzero)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.Homotopy.Group.Base using (1π')
open import Cubical.Homotopy.Group.SuspensionMap using (suspMapπ'Hom)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.Subgroup using (kerGroup≡)
open import ChosenCharts using (C)
open import ThreeByThree using (send; Period)
open import UnstableClient using (fifth-stem)
open import TwentySeventhCut using (A₆; A₇; E₆)
open import TwentySixthLine using (vanishing)
open import TwentySixthChart using (long; module L)
open import TwentySixthExact using (E₅)
open import BinaryFlagChart using (Triple)
open import TwentySixthChart using (Model)
import TwentyFifthSuspension as F
import TwentyFifthTernary as T₅
import TwentySixthDoubles as D
import TwentySixthTernary as T₆
import TwentySeventhTernary as T₇
import TwentyFive
import FifteenCubicMark

open IsGroupHom

private module Axes = InteriorPairImage.At 30 3 1 {C 4} {C 3} {A₆} {A₇}

private
  abstract
    vanished : isInKer E₆ T₆.commutator
    vanished = SixthSuspendedAxis.killed (fifth-stem 0)
      (fst (suspMapπ'Hom {A = S₊∙ 9} 23) (fst (fst (fst FifteenCubicMark.nine) fone)))

    live : ¬ (T₇.generator ≡ 1π' 27)
    live z = snotz (cong fst (sym (retEq (fst T₇.chart) fone)
      ∙ cong (invEq (fst T₇.chart)) (kerGroup≡ T₇.Primary.scale (T₇.marked ∙ z)
         ∙ sym (pres1 (snd T₇.chart))) ∙ retEq (fst T₇.chart) fzero))

module With (y : fst A₆) (p : D.half y) where
  private
    module A = D.Chosen y p
    module R = Axes.For A.twenty-six-six E₆

  private
    abstract
      first : isInKer E₆ (fst (fst A.twenty-six-six) ((fone , fzero) , fzero , fzero , fzero))
      first = cong (fst E₆) A.first ∙ vanishing L.generator

      fifth : isInKer R.read ((fzero , fzero) , fone , fzero , fzero)
      fifth = TwentyFive.seven _ (send {n = 5} R.read
        ((fzero , fzero) , fone , fzero , fzero) refl)

      last : isInKer R.read ((fzero , fzero) , fzero , fzero , fone)
      last = cong (fst E₆) (A.S.Integral.three (fzero , fone) ∙ T₆.second) ∙ vanished

      binary : fst R.column TwelveImagePair.u ≡ fst E₆ y
      binary = cong (fst E₆) A.second

      ternary : fst R.column TwelveImagePair.v ≡ T₇.generator
      ternary = cong (fst E₆) (A.S.Integral.three (fone , fzero) ∙ T₆.first)

      order : ¬ Period 2 A₇ (fst R.column TwelveImagePair.u)
      order q = snd (D.short y p) (subst (Period 2 A₇) binary q)

      third : ¬ isInKer R.column TwelveImagePair.v
      third q = live (sym ternary ∙ q)

    module M = TwelveImagePair.Along R.column order third

  open R.Given first fifth last M.mono public using (chart; formula; kernel; kernel-β)

  abstract
    four : fst (fst (fst chart) (fone , fzero)) ≡ fst E₆ y
    four = binary
    three : fst (fst (fst chart) (fzero , fone)) ≡ T₇.generator
    three = ternary

  private
    module S = InteriorPairImage.Through 2 {Triple} {Model} {C 5} {C 3}
      {T₅.G} {A₆} F.twenty-five-five A.twenty-six-six E₅ F.E

  abstract
    from-five : (u : fst Triple) (t : fst (C 3)) →
      fst E₅ (fst (fst F.twenty-five-five) (u , t)) ≡
      fst (fst A.twenty-six-six) (F.E u , fzero , t , fzero)
    from-five = S.append (F.With.formula y p)
      (cong (fst E₅) (F.Integral.three fone ∙ T₅.marked)
        ∙ sym (A.S.Integral.three (fone , fzero) ∙ T₆.first))
