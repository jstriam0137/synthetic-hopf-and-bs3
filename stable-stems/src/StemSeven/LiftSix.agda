{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StemSeven.LiftSix where

open import Cubical.Foundations.Prelude

private
  module LowerDegrees where
    -- Powers represented by actual pointed maps, including the commutation
    -- with arbitrary self-maps used in comparing the two attachments.
    open import Cubical.Foundations.Pointed
    open import Cubical.Data.Nat using (ℕ; zero; suc; _·_)
    open import Cubical.Data.Int.Base using (pos; ℤ)
    open import Cubical.HITs.Sn using (S₊∙)
    import Cubical.HITs.Susp
    import Cubical.HITs.SetTruncation as ST
    open import Cubical.Homotopy.Group.Base
    open import Cubical.Homotopy.Group.PinSn using (πₙ'Sⁿ-gen-by-idfun)
    open import Cubical.Homotopy.Group.SuspensionMap using (suspMapπ'Hom)
    open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
    open import Cubical.Algebra.Group.Morphisms
    open import Cubical.Algebra.Group.MorphismProperties using (makeIsGroupHom)
    open import Cubical.Algebra.Group.Properties using (module GroupTheory)
    open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
    open import Cubical.Algebra.AbGroup.Base using (Group→AbGroup)
    open import Cubical.Algebra.AbGroup.Properties using (ℤ·isHom)
    open import StemThree.TwoPrimaryReadout using (multiply)
    open import StemSeven.EtaPre using (module With)

    module At (n : ℕ) where
      X = S₊∙ (suc n)
      D = π'Gr n X
      unit : fst D
      unit = ST.∣ idfun∙ X ∣₂
      d : ℕ → X →∙ X
      d zero = const∙ _ _
      d (suc k) = ∙Π (idfun∙ _) (d k)

      abstract
        degree : (k : ℕ) → ST.∣ d k ∣₂ ≡ pos k ℤ[ D ]· unit
        degree zero = refl
        degree (suc k) = cong (·π' n unit) (degree k)

        apply : {B : Pointed₀} (f : X →∙ B) (k : ℕ) →
          ST.∣ f ∘∙ d k ∣₂ ≡ pos k ℤ[ π'Gr n B ]· ST.∣ f ∣₂
        apply {B} f k = let h = π'∘∙Hom n f in
          cong (fst h) (degree k) ∙ homPresℤ· h unit (pos k)
            ∙ cong (pos k ℤ[ π'Gr n B ]·_) (cong ST.∣_∣₂ (∘∙-idˡ f))

        suspend : (k : ℕ) → fst (suspMapπ'Hom n) ST.∣ d k ∣₂ ≡
          pos k ℤ[ π'Gr (suc n) (S₊∙ (suc (suc n))) ]· ST.∣ idfun∙ _ ∣₂
        suspend k = let h = suspMapπ'Hom {A = X} n in
          cong (fst h) (degree k) ∙ homPresℤ· h unit (pos k)
            ∙ cong (pos k ℤ[ π'Gr (suc n) (S₊∙ (suc (suc n))) ]·_)
              (cong ST.∣_∣₂ (sym (With.to-normal (idfun∙ X)) ∙ same))
          where
          same : With.straight (idfun∙ X) ≡ idfun∙ _
          same i .fst Cubical.HITs.Susp.north = Cubical.HITs.Susp.north
          same i .fst Cubical.HITs.Susp.south = Cubical.HITs.Susp.south
          same i .fst (Cubical.HITs.Susp.merid z j) = Cubical.HITs.Susp.merid z j
          same i .snd = refl

    module Five where
      open At 4 public
      private
        scale : (k : ℕ) → GroupHom D D
        scale k = (pos k ℤ[ D ]·_) , makeIsGroupHom
          (ℤ·isHom (pos k) (Group→AbGroup D (π'-comm 3)))

      abstract
        left : (h : S₊∙ 5 →∙ S₊∙ 5) (k : ℕ) (p : ST.∣ h ∣₂ ≡ pos k ℤ[ D ]· unit) →
          (u : S₊∙ 5 →∙ S₊∙ 5) → ST.∣ h ∘∙ u ∣₂ ≡ pos k ℤ[ D ]· ST.∣ u ∣₂
        left h k p u = let r = πₙ'Sⁿ-gen-by-idfun 4 ST.∣ u ∣₂
                           send = π'∘∙Hom 4 h
                       in cong (fst send) (snd r) ∙ homPresℤ· send unit (fst r)
                         ∙ cong (fst r ℤ[ D ]·_) (cong ST.∣_∣₂ (∘∙-idˡ h) ∙ p)
                         ∙ sym (homPresℤ· (scale k) unit (fst r))
                         ∙ cong (pos k ℤ[ D ]·_) (sym (snd r))

        through : {B : Pointed₀} (g : S₊∙ 5 →∙ B) (k : ℕ) (u : S₊∙ 5 →∙ S₊∙ 5) →
          ST.∣ (g ∘∙ d k) ∘∙ u ∣₂ ≡ pos k ℤ[ π'Gr 4 B ]· ST.∣ g ∘∙ u ∣₂
        through g k u = let h = π'∘∙Hom 4 g in
          cong ST.∣_∣₂ (∘∙-assoc g (d k) u)
          ∙ cong (fst h) (left (d k) k (degree k) u) ∙ homPresℤ· h ST.∣ u ∣₂ (pos k)

    module Square (B : Pointed₀) (p : B →∙ S₊∙ 5) where
      open Five
      G = π'Gr 4 B
      send = π'∘∙Hom 4 p
      private
        module A = GroupStr (snd G)
        module Z = GroupStr (snd D)
        open IsGroupHom
        scale : (k : ℕ) → GroupHom G G
        scale k = (pos k ℤ[ G ]·_) , makeIsGroupHom (ℤ·isHom (pos k) (Group→AbGroup G (π'-comm 3)))

        compare : (k : ℕ) → ((x : fst G) → isInKer send x → isInKer (scale k) x) →
          (x y : fst G) → fst send x ≡ fst send y → fst (scale k) x ≡ fst (scale k) y
        compare k low x y e = GroupTheory.·CancelR G (A.inv (fst (scale k) y))
          (sym (cong (fst (scale k) x A.·_) (presinv (snd (scale k)) y))
            ∙ sym (pres· (snd (scale k)) x (A.inv y))
            ∙ low (x A.· A.inv y) (pres· (snd send) x _ ∙ cong₂ Z._·_ e (presinv (snd send) y) ∙ Z.·InvR _)
            ∙ sym (A.·InvR _))

      abstract
        lift-square : (k m : ℕ) → ((x : fst G) → isInKer send x → pos k ℤ[ G ]· x ≡ 1π' 5) →
          (a g : S₊∙ 5 →∙ B) → ST.∣ p ∘∙ g ∣₂ ≡ pos m ℤ[ D ]· unit →
          ST.∣ (g ∘∙ d k) ∘∙ (p ∘∙ a) ∣₂ ≡ ST.∣ a ∘∙ d (k · m) ∣₂
        lift-square k m low a g eq = let u = p ∘∙ a in
          through g k u
          ∙ compare k low ST.∣ g ∘∙ u ∣₂ (pos m ℤ[ G ]· ST.∣ a ∣₂)
              (cong ST.∣_∣₂ (sym (∘∙-assoc p g u)) ∙ left (p ∘∙ g) m eq u
                ∙ sym (homPresℤ· send ST.∣ a ∣₂ (pos m)))
          ∙ sym (multiply G ST.∣ a ∣₂ k m) ∙ sym (apply a (k · m))

private
  module LowerSquare where
    -- Build a lift across the lower two cells with upper degree eight.
    -- Two kills the fourth attaching class and four kills the ambiguity
    -- of the resulting lift in dimension five.
    open import Cubical.Foundations.Pointed
    open import Cubical.Foundations.Function using (_∘_)
    open import Cubical.Foundations.Isomorphism using (Iso)
    open import Cubical.Data.Int.Base using (pos)
    open import Cubical.Data.Unit using (tt)
    open import Cubical.HITs.Sn using (S₊; S₊∙; ptSn; sphereConnected)
    import Cubical.HITs.SetTruncation as ST
    import Cubical.HITs.PropositionalTruncation as T
    import Cubical.HITs.Truncation as Tr
    import Cubical.HITs.Pushout as P
    open import Cubical.Homotopy.Connected
    open import Cubical.Homotopy.Group.Base
    open import Cubical.Algebra.Group.Base using (GroupStr)
    open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
    open import StemThree.TwoPrimaryReadout using (multiply)
    open import FiveSphereFactor using (five-four-square)
    open import StemSeven.CircleExponents using (Exponent; four; five)
    open import StemSeven.CellCollapse using (collapse)
    open import StemSeven.SphereCoextension using (module Over)
    import StemSeven.LowExcision as Ex

    d8 : S₊∙ 5 →∙ S₊∙ 5
    d8 = LowerDegrees.Five.d 8

    degree : ST.∣ d8 ∣₂ ≡ pos 8 ℤ[ LowerDegrees.Five.D ]· LowerDegrees.Five.unit
    degree = LowerDegrees.Five.degree 8

    private
      abstract
        double : Exponent 2 (π'Gr 4 (S₊∙ 4))
        double x = cong (·π' 4 x) (GroupStr.·IdR (snd (π'Gr 4 (S₊∙ 4))) x) ∙ five-four-square x

    module At (a₃ : S₊ 3 → S₊ 3) (a₄ : S₊ 4 → P.cofib a₃)
      (r₄ : P.cofib a₄ → S₊ 4) (e₄ : (x : P.cofib a₃) → r₄ (P.inr x) ≡ collapse x) where

      X = P.cofib∙ a₃
      Y = P.cofib∙ a₄
      private
        module B = Ex.On 2 2 (S₊∙ 3) a₃ (sphereConnected 3)
        module U = B.At 3 2 (1 , refl) four
        module V = B.At 4 2 (0 , refl) five

        abstract
          conn : isConnected 3 (typ X)
          conn = isConnectedCofib 1 (isConnectedFunCancel' a₃ (λ _ → tt) 2
            (isConnected→isConnectedFun 3 (isConnectedSubtr 3 1 (sphereConnected 3)))
            (isConnected→isConnectedFun 2 (isConnectedSubtr 2 2 (sphereConnected 3))))

          higher : isConnected 3 (typ Y)
          higher = isConnectedCofib 1 (isConnectedFunCancel' a₄ (λ _ → tt) 2
            (isConnected→isConnectedFun 3 conn)
            (isConnected→isConnectedFun 2 (isConnectedSubtr 2 3 (sphereConnected 4))))

          exponent : Exponent 4 (π'Gr 4 X)
          exponent x = multiply V.G x 2 2 ∙ V.kernel (pos 2 ℤ[ V.G ]· x)
            (homPresℤ· V.send x (pos 2) ∙ double (fst V.send x))

          dies : (q : a₄ (ptSn 4) ≡ pt X) → pos 2 ℤ[ U.G ]· ST.∣ (a₄ , q) ∣₂ ≡ 1π' 4
          dies q = U.free (a₄ , q) (r₄ (P.inl tt)) (λ z → sym (e₄ (a₄ z)) ∙ sym (cong r₄ (P.push z)))

        module M = Ex.On 3 1 X a₄ conn
        module N = M.At 4 4 (0 , refl) exponent
        module Q = LowerDegrees.Square Y M.project

        abstract
          lift-two : T.∥ Σ[ g ∈ (S₊∙ 5 →∙ Y) ]
            ST.∣ M.project ∘∙ g ∣₂ ≡ pos 2 ℤ[ LowerDegrees.Five.D ]· LowerDegrees.Five.unit ∥₁
          lift-two = Tr.rec T.squash₁ (λ q → T.map
            (λ { (g , p) → g , p ∙ LowerDegrees.At.suspend 3 2 })
            (Over.extend {m = 3} (a₄ , q) ST.∣ LowerDegrees.At.d 3 2 ∣₂
              (LowerDegrees.At.apply 3 (a₄ , q) 2 ∙ dies q)))
            (fst (isConnectedPath 1 (isConnectedSubtr 2 1 conn) (a₄ (ptSn 4)) (pt X)))

          square : (a : S₊∙ 5 →∙ Y) → T.∥ Σ[ h ∈ (S₊∙ 5 →∙ Y) ]
            h ∘∙ (M.project ∘∙ a) ≡ a ∘∙ d8 ∥₁
          square a = T.rec T.squash₁ (λ { (g , p) →
            T.map (λ q → (g ∘∙ LowerDegrees.Five.d 4) , q) (Iso.fun ST.PathIdTrunc₀Iso
              (Q.lift-square 4 2 N.kernel a g p)) }) lift-two

      abstract
        commute : (a₅ : S₊ 5 → typ Y) → T.∥ Σ[ h ∈ (S₊ 5 → typ Y) ]
          h ∘ (collapse ∘ a₅) ≡ a₅ ∘ fst d8 ∥₁
        commute a₅ = Tr.rec T.squash₁ (λ q → T.map (λ { (h , p) → fst h , cong fst p })
          (square (a₅ , q))) (fst (isConnectedPath 1 (isConnectedSubtr 2 1 higher) (a₅ (ptSn 5)) (pt Y)))

-- Compare the isolated (5,6) pair with the actual six-skeleton.
-- The upper sphere sees the suspension of a degree-eight map.
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.GroupoidLaws using (cong-∙; rUnit)
open import Cubical.Data.Unit using (tt)
open import Cubical.HITs.Sn using (S₊)
open import Cubical.HITs.Susp using (suspFun; merid)
import Cubical.HITs.Pushout as P
import Cubical.HITs.PropositionalTruncation as T
open import StemSeven.CellCollapse using (collapse)
open import StemSeven.PairCollapse using (inc)
open import StemSeven.EnhancedChain using (Enhanced)
open LowerSquare public using (d8; degree)

private
  module Map {A B C D : Type₀} (f : A → B) (g : C → D)
    (d : A → C) (h : B → D) (q : h ∘ f ≡ g ∘ d) where
    lift-cone : P.cofib f → P.cofib g
    lift-cone (P.inl tt) = P.inl tt
    lift-cone (P.inr b) = P.inr (h b)
    lift-cone (P.push a i) = (P.push (d a) ∙ cong (inc g) (sym (funExt⁻ q a))) i

    quotient : (x : P.cofib f) → collapse (lift-cone x) ≡ suspFun d (collapse x)
    quotient (P.inl tt) = refl
    quotient (P.inr b) = refl
    quotient (P.push a i) j = (cong-∙ (collapse {u = g}) (P.push (d a))
      (cong (inc g) (sym (funExt⁻ q a))) ∙ sym (rUnit (merid (d a)))) j i

module For (t : Enhanced) where
  open Enhanced t
  X₆ = P.cofib a₅
  u : S₊ 5 → S₊ 5
  u = collapse ∘ a₅

  abstract
    splitting : T.∥ Σ[ s ∈ (P.cofib u → X₆) ]
      ((x : P.cofib u) → collapse (s x) ≡ suspFun (fst d8) (collapse x)) ∥₁
    splitting = T.map (λ { (h , p) → Map.lift-cone u a₅ (fst d8) h p ,
      Map.quotient u a₅ (fst d8) h p }) (LowerSquare.At.commute a₃ a₄ r₄ e₄ a₅)
