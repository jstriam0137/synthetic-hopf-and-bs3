{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module EighteenTenObstruction where

-- The adjoint bracket detects a class outside the suspension
-- image, using the product with ν² to rule out a lift.

open import Cubical.Foundations.Pointed
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST

private module FibreProductCriterion where
  -- A cyclic product test for desuspension. The lift l identifies
  -- πₙ X with πₙ(fib h). If k detects every class of πₙ ΩZ
  -- modulo doubles, then a nonzero product fg in the kernel of i
  -- obstructs desuspension of the bracket ⟨i f,g,k⟩.

  open import Cubical.Foundations.Prelude

  private module FibreLoopReading where
    -- A lift l of i through the fibre of h sends the fibre of i
    -- into ΩZ, up to the pointed comparison with the boundary of h.
    open import Cubical.Foundations.GroupoidLaws using (lUnit)
    open import Cubical.Foundations.Path using (compPathl-cancel)
    open import Cubical.Data.Nat using (ℕ)
    open import Cubical.Homotopy.Loopspace using (Ω)
    open import Cubical.Homotopy.Group.LES using (module π'LES)
    open import Cubical.Homotopy.Group.Base using (π'; π'∘∙Hom)
    open import Cubical.Homotopy.Connected using (isConnected; isConnectedPath)
    import Cubical.HITs.Truncation as Tr
    open import HopfInvariantOne.Geometry.FiberSquareNaturality using (boundary)
    open import SuspendedClasses using (pointed)
    open ST using (∣_∣₂)

    module Over {X Y Z : Pointed₀} (i : X →∙ Y) (h : Y →∙ Z)
        (l : X →∙ π'LES.fib h) (triangle : (x : typ X) → fst (fst l x) ≡ fst i x) where
      module A = π'LES i
      module B = π'LES h using (fib)
      private
        read : typ A.fib → typ (Ω Z)
        read (x , p) = sym (snd h) ∙ sym (cong (fst h) (triangle x ∙ p)) ∙ snd (fst l x)
        abstract
          value : (x : typ A.fib) → fst (boundary h) (read x) ≡ fst l (fst x)
          value (x , p) = move _ (sym (triangle x ∙ p)) (snd (fst l x))
            where
            move : (y : typ Y) (q : pt Y ≡ y) (u : fst h y ≡ pt Z) →
              Path (typ B.fib) (pt Y , snd h ∙ sym (snd h) ∙ cong (fst h) q ∙ u) (y , u)
            move y q = J (λ y q → (u : fst h y ≡ pt Z) →
              Path (typ B.fib) (pt Y , snd h ∙ sym (snd h) ∙ cong (fst h) q ∙ u) (y , u))
              (λ u → cong (pt Y ,_) (compPathl-cancel (snd h) (refl ∙ u) ∙ sym (lUnit u))) q

      abstract
        choose : isConnected 2 (typ (Ω Z)) → isConnected 3 (typ B.fib) →
          T.∥ Σ[ r ∈ (A.fib →∙ Ω Z) ] ((n : ℕ) (v : π' (Cubical.Data.Nat.suc n) A.fib) →
            fst (π'∘∙Hom n (boundary h)) (fst (π'∘∙Hom n r) v) ≡
              fst (π'∘∙Hom n l) (fst (A.fib→A n) v)) ∥₁
        choose cz cb = Tr.rec T.squash₁ (λ p → T.∣ (read , p) , (λ n →
          ST.elim (λ _ → ST.isSetPathImplicit) λ v →
            pointed cb (boundary h ∘∙ ((read , p) ∘∙ v)) (l ∘∙ ((fst , refl) ∘∙ v)) (funExt λ x → value (fst v x))) ∣₁)
          (fst (isConnectedPath 1 cz (read (pt A.fib)) (pt (Ω Z))))

  private module TodaOutsideImage where
    -- A representative in ⟨i f,g,h⟩ which comes from i would
    -- lift f g to the fibre along a class annihilated by h.
    open import Cubical.Data.Nat using (ℕ; suc)
    open import Cubical.Data.Sigma using (_×_)
    open import Cubical.HITs.Sn using (S₊∙)
    open import Cubical.Homotopy.Connected using (isConnectedFun; isConnected)
    open import Cubical.Algebra.Group.Morphisms using (isInKer; isInIm)
    import TodaFibreBoundary as B

    module At (n : ℕ) {X Y : Pointed₀} (i : X →∙ Y) where
      module D = B.Data i n using (module For; F; H; enter; proj)
      Result : Type₁
      Result = {A C : Pointed₀} (f : C →∙ X) (g : A →∙ C) (h : S₊∙ (suc n) →∙ A)
        (x : fst D.H) → D.For.U.Member f g h x → isInIm D.enter x →
        T.∥ Σ[ v ∈ (A →∙ D.F) ] (ST.∣ D.proj ∘∙ v ∣₂ ≡ ST.∣ f ∘∙ g ∣₂)
          × (ST.∣ v ∘∙ h ∣₂ ≡ ST.∣ const∙ _ _ ∣₂) ∥₁

    private
      module Strict (n : ℕ) {X : Pointed₀} {D : Type₀} (b : typ X → D)
        (cn : isConnected 3 D) (cf : isConnectedFun 3 b) where
        module A = B.Strict n {X} b cn cf using (module Terminal; i; zero; δ)
        abstract
          theorem : At.Result n A.i
          theorem f g h x m a = T.rec T.squash₁ (λ { (v , t) →
            T.map (λ { (w , l , p) → w , l , p ∙ cong (fst A.δ) (sym t) ∙ A.zero v })
              (A.Terminal.lift-value f g h x m) }) a

    abstract
      witness : (n : ℕ) {X Y : Pointed₀} (i : X →∙ Y) → isConnected 3 (typ Y) →
        isConnectedFun 3 (fst i) → At.Result n i
      witness n {X} {Y} (b , t) cy cb = J (λ y p → At.Result n {X} {typ Y , y} (b , p))
        (Strict.theorem n {X} b cy cb) t

  open import Cubical.Foundations.Equiv using (isEquiv; invEq; secEq; retEq)
  open import Cubical.Data.Nat using (ℕ; suc)
  open import Cubical.Data.Int.Base using (pos)
  open import Cubical.Relation.Nullary using (¬_)
  open import Cubical.Data.Empty using (isProp⊥)
  open import Cubical.HITs.Sn using (S₊∙)
  open import Cubical.Homotopy.Loopspace using (Ω)
  open import Cubical.Homotopy.Group.LES using (module π'LES)
  open import Cubical.Homotopy.Connected using (isConnectedFun; isConnected)
  open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom; 1π')
  open import Cubical.Algebra.Group.Morphisms
  open import Cubical.Algebra.Group.MorphismProperties
  open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
  open import HopfInvariantOne.Geometry.FiberSquareNaturality using (boundary)
  open import ThreeByThree using (Period)
  open import SuspendedClasses using (pointed)

  import HigherStems.Toda as Toda
  open IsGroupHom
  open ST using (∣_∣₂)

  module Over {X Y Z : Pointed₀} (i : X →∙ Y) (h : Y →∙ Z)
      (l : X →∙ π'LES.fib h) (triangle : (x : typ X) → fst (fst l x) ≡ fst i x)
      (cy : isConnected 3 (typ Y)) (ci : isConnectedFun 3 (fst i))
      (cz : isConnected 2 (typ (Ω Z))) (cb : isConnected 3 (typ (π'LES.fib h)))
      (n : ℕ) (e : isEquiv (fst (π'∘∙Hom n l)))
      (small : (x : fst (π'Gr n X)) → isInKer (π'∘∙Hom n i) x → Period 2 (π'Gr n X) x) where
    module A = π'LES i
    module B = π'LES h
    group = π'Gr n (Ω Z)
    private
      j = π'∘∙Hom n l
      a : GroupEquiv (π'Gr n X) (π'Gr n B.fib)
      a = (fst j , e) , snd j
      back = GroupEquiv→GroupHom (invGroupEquiv a)
      p = π'∘∙Hom n (boundary h)
      q = compGroupHom p back

      abstract
        agrees : (x : fst (π'Gr n X)) → fst (A.A→B n) x ≡ fst (B.fib→A n) (fst j x)
        agrees = ST.elim (λ _ → ST.isSetPathImplicit) λ g →
          pointed cy _ _ (funExt λ y → sym (triangle (fst g y)))

        vanish : (x : fst group) → isInKer (B.fib→A n) (fst p x)
        vanish = ST.elim (λ _ → ST.isSetPathImplicit) λ g → cong ∣_∣₂ (constantPointed≡ _ refl)

        two : (x : fst group) → Period 2 (π'Gr n X) (fst q x)
        two x = small _ (agrees (fst q x)
          ∙ cong (fst (B.fib→A n)) (secEq (fst a) (fst p x)) ∙ vanish x)

    module Test {m : ℕ} (k : S₊∙ (suc m) →∙ S₊∙ (suc n))
        (detect : (g : S₊∙ (suc n) →∙ Ω Z) → ∣ g ∘∙ k ∣₂ ≡ 1π' (suc m) →
          T.∥ Σ[ x ∈ fst group ] pos 2 ℤ[ group ]· x ≡ ∣ g ∣₂ ∥₁) where

      private
        abstract
          vanishes : (v : S₊∙ (suc n) →∙ A.fib) → ∣ v ∘∙ k ∣₂ ≡ 1π' (suc m) →
            isInKer (A.fib→A n) ∣ v ∣₂
          vanishes v z = T.rec (ST.squash₂ _ _) (λ { (r , t) → T.rec (ST.squash₂ _ _)
            (λ { (x , m) → sym (retEq (fst a) _) ∙ cong (fst back) (sym (t n ∣ v ∣₂))
              ∙ cong (fst q) (sym m) ∙ homPresℤ· q x (pos 2) ∙ two x })
            (detect (r ∘∙ v) (cong ∣_∣₂ (∘∙-assoc r v k)
              ∙ cong (fst (π'∘∙Hom _ r)) z ∙ pres1 (snd (π'∘∙Hom _ r)))) })
            (FibreLoopReading.Over.choose i h l triangle cz cb)

      abstract
        outside : {D : Pointed₀} (f : D →∙ X) (g : S₊∙ (suc n) →∙ D) →
          ¬ (∣ f ∘∙ g ∣₂ ≡ 1π' (suc n)) → (x : fst (π'Gr (suc m) Y)) →
          Toda.Bracket.Member (i ∘∙ f) g k x → ¬ isInIm (A.A→B (suc m)) x
        outside f g nz x m t = T.rec isProp⊥ (λ { (v , p , z) → nz (sym p ∙ vanishes v z) })
          (TodaOutsideImage.witness _ i cy ci f g k x m t)

open import Cubical.Foundations.Prelude hiding (lower)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.Data.Empty using (isProp⊥)
open import Cubical.HITs.Sn using (S₊∙; sphereConnected)
open import Cubical.HITs.Susp using (toSuspPointed)
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Homotopy.Group.LES using (module π'LES)
open import Cubical.Homotopy.Connected using (isConnectedFunSubtr; isConnectedSubtr; isConnectedPath)
open import Cubical.Homotopy.Freudenthal using (isConnectedσ)
open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom; 1π')
open import Cubical.Homotopy.Group.SuspensionMap using (suspMap; suspMapπ'Hom; bot□)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open import SuspendedClasses using (normalize)
open import LowProducts using (η)
open import ThreeByThree using (Period)
open import EighteenNineBound using (E₉; B)
open import EighteenNuCubeTest using (k; detects)
import EighteenTenProducts as Products
import NineLetterFibre as N
import ElevenHighKernel as Old
import NineNu

import BinaryMooreHopf
import HigherStems.Toda as Toda
open IsGroupHom
open ST using (∣_∣₂)

private
  i = toSuspPointed (S₊∙ 9)
  module A = π'LES i
  open N.L.Source using (adj; up; down)
  E = suspMapπ'Hom {A = S₊∙ 9}
  module X = GroupStr (snd (π'Gr 26 (S₊∙ 9)))
  module Y = GroupStr (snd B)
  module R = GroupTheory B using (invInv)

  abstract
    square : (n : ℕ) (u : fst (π'Gr n (S₊∙ 9))) →
      fst (E n) u ≡ fst (up n) (fst (A.A→B n) u)
    square n = ST.elim (λ _ → ST.isSetPathImplicit) λ g → cong ∣_∣₂ (bot□ {A = S₊∙ 9} n g)

    lower : (n : ℕ) (u : fst (π'Gr n (S₊∙ 9))) →
      fst (A.A→B n) u ≡ fst (down n) (fst (E n) u)
    lower n u = sym (Iso.ret (fst (adj n)) _) ∙ cong (fst (down n)) (sym (square n u))

    small : (x : fst Old.A₉) → isInKer (A.A→B 19) x → Period 2 Old.A₉ x
    small x p = Old.nine x (square 19 x ∙ cong (fst (up 19)) p ∙ pres1 (snd (up 19)))

  module At (h : N.James) (p : N.Agreement h) where
    module J = N.On h p using (module RangeOf; first; j)
    module C = FibreProductCriterion.Over i h J.j (λ _ → refl)
      (isConnectedSubtr 3 7 (isConnectedPath 10 (sphereConnected 10) _ _))
      (isConnectedFunSubtr 3 15 _ (isConnectedσ 8 {A = S₊∙ 9} (sphereConnected 9)))
      (isConnectedSubtr 2 16 (isConnectedPath 18 (isConnectedPath 19 (sphereConnected 19) _ _) _ _))
      (isConnectedSubtr 3 7 J.first) 19 (J.RangeOf.comparison 18 13 refl) small using (module Test)
    module Test = C.Test k detects

module With (g : S₊∙ 20 →∙ S₊∙ 10)
    (first : ∣ η 6 ∘∙ g ∣₂ ≡ NineNu.wν) (last : ∣ g ∘∙ k ∣₂ ≡ 1π' 26) where
  G = suspMap 19 g
  H = suspMap 25 k
  module Br = Toda.Bracket (η 7) G H
  f = i ∘∙ η 6
  module Start = Toda.Bracket f g k
  private
    module Q = BinaryMooreHopf.Transfer.On (S₊∙ 9) f g k (η 7) using (send)
    abstract
      vanishes : ∣ f ∘∙ g ∣₂ ≡ 1π' 20
      vanishes = cong ∣_∣₂ (∘∙-assoc i (η 6) g) ∙ cong (fst (A.A→B 19)) first
        ∙ lower 19 NineNu.wν ∙ cong (fst (down 19)) NineNu.killed ∙ pres1 (snd (down 19))

      excludes : (t : fst (π'Gr 26 (Ω (S₊∙ 10)))) → Start.Member t →
        ¬ isInIm E₉ (Y.inv (fst (up 26) t))
      excludes t m q = T.rec isProp⊥ (λ { (h , p) →
        At.Test.outside h p (η 6) g (λ z → NineNu.nonzero (sym first ∙ z)) t m
          (T.map (λ { (v , e) → X.inv v , lower 26 (X.inv v)
            ∙ cong (fst (down 26)) (presinv (snd E₉) v ∙ cong Y.inv e ∙ R.invInv _)
            ∙ Iso.ret (fst (adj 26)) t }) q) }) N.extension

  abstract
    original : T.∥ Start.Candidate ∥₁
    original = Start.from-null-classes vanishes last

    transfer : (t : fst (π'Gr 26 (Ω (S₊∙ 10)))) → Start.Member t → Br.Member (Y.inv (fst (up 26) t))
    transfer t m =
      subst2 (λ a b → Toda.Bracket.Member (η 7) a b (Y.inv (fst (up 26) t)))
        (normalize 19 g) (normalize 25 k) (Q.send (sym (square 9 ∣ η 6 ∣₂)) t m)

    exists : T.∥ Σ[ x ∈ fst B ] Br.Member x × (¬ isInIm E₉ x) ∥₁
    exists = T.map (λ { (t , m) → Y.inv (fst (up 26) t) , transfer t m , excludes t m }) original

open With Products.g Products.first Products.last public

-- Identify the two suspended maps independently of the choice
-- of tracks used in the adjunction.
open import TenthSuspensions using (module Eleven)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import HigherStems.ScalarComposition using (source-degree)
open import StableStems.SeventhRange using () renaming (projection to σ)
open import LowProducts using (ν)
open import HopfLiftDesuspension using (suspend-composite-at)
import NullHopf
import TenthDetection

abstract
  whitehead : ∣ G ∣₂ ≡ Eleven.square
  whitehead = cong (fst NullHopfStep) (source-degree 19 3 (σ 1 ∘∙ ν 12)
    ∙ cong (pos 3 ℤ[ π'Gr 19 (S₊∙ 10) ]·_) (sym NullHopf.at-ten))
    ∙ homPresℤ· NullHopfStep NullHopf.s₁₀ (pos 3)
    ∙ TenthDetection.Whitehead.eleven
    where
    NullHopfStep : GroupHom (π'Gr 19 (S₊∙ 10)) (π'Gr 20 (S₊∙ 11))
    NullHopfStep = suspMapπ'Hom {A = S₊∙ 10} 19

  square-nu : H ≡ ν 16 ∘∙ ν 19
  square-nu = suspend-composite-at 22 25 (ν 15) (ν 18)
