{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StemSeven.JamesNine where

private
  module ChainReading where
    -- The bottom pair dies after multiplication by four. This gives a
    -- readout on the iterated quotient without fixing any trivializations.
    open import Cubical.Foundations.Prelude
    open import Cubical.Foundations.Function using (_∘_; idfun)
    open import Cubical.Foundations.Equiv using (fiber)
    open import Cubical.Foundations.Isomorphism using (Iso)
    open import Cubical.Foundations.Pointed
    open import Cubical.Data.Int.Base using (pos)
    open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
    open import Cubical.HITs.Sn using (S₊; S₊∙; ptSn)
    import Cubical.HITs.SetTruncation as ST
    import Cubical.HITs.PropositionalTruncation as T
    import Cubical.HITs.Pushout as P
    open import Cubical.Homotopy.Group.SuspensionMap using (botᵣIso)
    import SyntheticGeometry.Cellular.HomotopyDimension as Dim
    open import StemSeven.ProjectiveExtension using (L; power; module Sphere)
    open import StemSeven.SphereAction using (scale; module Read)
    open import StemSeven.FromThree using (S)
    open import StemSeven.MooreGeometry using (Represents; section)
    open import StemSeven.MooreBottom using (module Pair)
    open import StemSeven.MooreJamesCell using (R; b)
    open import StemSeven.MooreTop using (Degree)
    open import StemSeven.MooreTower using (Tower)
    open import StemSeven.MooreReadout using (TowerTest; Readout)
    open import StemSeven.CellCollapse
    open import StemSeven.CellChain
    open import StemSeven.PairQuotient using (module Q)

    private
      a = botᵣIso {A = S₊∙ 2} 9
      abstract
        loops : Represents (idfun L)
        loops = ST.elim (λ _ → isProp→isSet T.squash₁) λ g →
          T.∣ fst (Iso.inv a g) , Read.pointed 8 (Iso.inv a g) ∙ cong ST.∣_∣₂ (Iso.sec a g) ∣₁

        total : Represents (λ (x : R) → fst x)
        total x = T.rec T.squash₁ (λ { (y , p) → T.map
          (λ { (z , q) → z , cong (Sphere.value 8) q ∙ p }) (section b y) }) (loops x)

    module For (t : Chain R) where
      open On t
      module V = Q a₄ a₅ a₆ a₇ a₈ a₉
      w : S₊ 9 → S₊ 9
      w = collapse ∘ a₉
      Input = Σ[ p ∈ w (ptSn 9) ≡ ptSn 9 ] Degree (w , p) 5

      private
        tower : Input → Tower
        tower pd = record
          { A = V.Y6 ; B = V.Y8 ; C = V.Y10
          ; i = V.i ; j = V.j ; ci = V.ci ; cj = V.cj
          ; u = V.u ; v = V.v ; w = w , fst pd ; degree = snd pd
          ; first = V.first ; next = V.next ; last = V.last }

        proj : X₁₀ → L
        proj = fst ∘ link
        lo : X₄ → X₁₀
        lo x = P.inr (P.inr (P.inr (P.inr (P.inr (P.inr x)))))

        abstract
          represent : Represents proj
          represent x = T.rec T.squash₁ (λ { (y , p) → T.map
            (λ h → (λ z → fst (h z)) , cong (Sphere.value 8)
              (funExt λ z → cong fst (snd (h z))) ∙ p)
            (Dim.sphere 9 (λ z → fiber link (y z)) (λ z → covers (y z))) }) (total x)

          out : (d : Input) → ((z : X₄) → power 4 (proj (lo z)) ≡ refl) → Readout (tower d)
          out d h = fst r' , λ x → T.map (λ { (y , p) →
            V.q10 ∘ y , cong (Sphere.value 8) (funExt λ z → snd r' (y z))
              ∙ scale 8 4 (proj ∘ y) ∙ cong (pos 4 ℤ[ S ]·_) p }) (represent x)
            where
            r' : Σ[ s ∈ (typ V.Y10 → L) ] ((x : X₁₀) → s (V.q10 x) ≡ power 4 (proj x))
            r' = V.descend (power 4 ∘ proj) refl h

      abstract
        build : T.∥ Input ∥₁ → TowerTest
        build = T.rec T.squash₁ λ d → T.map (λ h → tower d , out d h)
          (Pair.null a₃ (proj ∘ lo))

private
  module TopObstruction where
    -- A retraction of the ninth attaching map would make every map
    -- from the ten-skeleton to K(ℤ,10) constant. Eleven-connectivity
    -- then forces the same conclusion on R, contradicting the integral
    -- class detected by reduction modulo five.
    open import Cubical.Foundations.Prelude
    open import Cubical.Foundations.Isomorphism using (Iso)
    open import Cubical.Foundations.HLevels using (isOfHLevelPath')
    open import Cubical.Foundations.GroupoidLaws using (assoc; rCancel; lUnit)
    open import Cubical.Data.Nat using (ℕ; suc)
    open import Cubical.Data.Unit using (Unit; tt)
    open import Cubical.Data.Empty using (⊥)
    open import Cubical.HITs.Sn using (S₊; sphereConnected)
    import Cubical.HITs.Truncation as Tr
    import Cubical.HITs.PropositionalTruncation as T
    import Cubical.HITs.SetTruncation as ST
    import Cubical.HITs.Pushout as P
    open import Cubical.Homotopy.Connected
    open import Cubical.ZCohomology.Base
    open import Cubical.ZCohomology.GroupStructure
    open import Cubical.ZCohomology.Properties using (coHomPointedElim; isConnectedKn)
    import SyntheticGeometry.Cellular.HomotopyDimension as D
    open import StemSeven.CellCollapse using (collapse)
    open import StemSeven.CellChain using (Chain)
    import StemSeven.CellChain as Cells
    open import StemSeven.MooreJamesCell using (R)
    open import StemSeven.MooreJamesGysin using (class₅)
    open import StemSeven.MooreJamesOrder using (nonzero)

    private
      point : (n : ℕ) → D.Dimension ℓ-zero n Unit
      point 0 = D.unit
      point (suc n) = D.weaken (point n)

      K = coHomK 10

      module Retract {X : Type₀} (w : S₊ 9 → X)
        (r : X → S₊ 9) (e : (z : S₊ 9) → r (w z) ≡ z)
        (g : P.cofib w → K) (p : (x : X) → g (P.inr x) ≡ 0ₖ 10) where
        v : P.cofib w
        v = P.inl tt
        -- Change the chosen nullhomotopy on X so that at each
        -- attaching point it agrees with the given cone path.
        adjust : S₊ 9 → 0ₖ 10 ≡ g v
        adjust z = sym (p (w z)) ∙ sym (cong g (P.push z))

        q : (x : X) → g (P.inr x) ≡ g v
        q x = p x ∙ adjust (r x)

        agree : (z : S₊ 9) → q (w z) ≡ sym (cong g (P.push z))
        agree z = cong (p (w z) ∙_) (cong adjust (e z))
          ∙ assoc (p (w z)) (sym (p (w z))) (sym (cong g (P.push z)))
          ∙ cong (_∙ sym (cong g (P.push z))) (rCancel (p (w z))) ∙ sym (lUnit _)

        square : (z : S₊ 9) → PathP (λ i → g (P.push z i) ≡ g v) refl (q (w z))
        square z = subst (λ u → PathP (λ i → g (P.push z i) ≡ g v) refl u)
          (sym (agree z)) (λ i j → g (P.push z (i ∧ ~ j)))

        constant : (y : P.cofib w) → g y ≡ g v
        constant (P.inl tt) = refl
        constant (P.inr x) = q x
        constant (P.push z i) = square z i

    module On (t : Chain R) where
      open Cells.On t
      private
        X₉ = P.cofib a₈
        abstract
          dimension : D.Dimension ℓ-zero 9 X₉
          dimension = D.pushout 8 (λ _ → tt) a₈ (D.sphere 8) (point 9) (D.weaken dim)

          compare : isConnectedFun 11 link
          compare = isConnectedComp read _ 11 (isConnectedFunSubtr 11 1 _ connected)
            (inrConnected 11 (λ _ → tt) a₁₀ (isConnected→isConnectedFun 11 (sphereConnected 10)))

          trivial : (r : X₉ → S₊ 9) → ((z : S₊ 9) → r (a₉ z) ≡ z) →
            (x : coHom 10 R) → x ≡ 0ₕ 10
          trivial r e = coHomPointedElim 9 (link (P.inl tt)) (λ _ → ST.squash₂ _ _)
            λ f base → T.rec (ST.squash₂ _ _) (λ p → cong ST.∣_∣₂
              (funExt (Iso.inv (elim.isIsoPrecompose link 11
                (λ z → (f z ≡ 0ₖ 10) , isOfHLevelPath' 11 (Tr.isOfHLevelTrunc 12) _ _)
                compare) (λ y → Retract.constant a₉ r e (λ z → f (link z)) p y ∙ base))))
              (dimension (λ x → f (link (P.inr x)) ≡ 0ₖ 10)
                (λ _ → isConnectedPath 10 (isConnectedKn 9) _ _))

      abstract
        no-inverse : (h : S₊ 9 → S₊ 9) → ((x : S₊ 9) → h (collapse (a₉ x)) ≡ x) → ⊥
        no-inverse h e = nonzero (trivial (λ x → h (collapse x)) e class₅)

private
  module TopRestriction where
    -- The connecting class for the final even cell extends over
    -- the next cell. A 12-connected comparison then controls it.
    open import Cubical.Foundations.Prelude
    open import Cubical.Foundations.Function using (_∘_)
    open import Cubical.Foundations.Isomorphism using (Iso)
    open import Cubical.Data.Nat using (ℕ; suc)
    open import Cubical.Data.Int.Base using (pos)
    open import Cubical.Data.Unit using (tt)
    open import Cubical.HITs.Sn using (S₊)
    open import Cubical.HITs.Susp using (Susp; north; south; merid)
    import Cubical.HITs.PropositionalTruncation as T
    import Cubical.HITs.SetTruncation as ST
    import Cubical.HITs.Truncation as Tr
    import Cubical.HITs.Pushout as P
    open import Cubical.Homotopy.Connected
    open import Cubical.ZCohomology.Base
    open import Cubical.ZCohomology.GroupStructure
    open import Cubical.ZCohomology.Properties using (isConnectedKn)
    open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
    open import StemSeven.CellCollapse
    import StemSeven.ConeBoundary as B
    import StemSeven.CubeSuspension as S
    import SyntheticGeometry.Cellular.HomotopyDimension as Dim

    private
      module Through (n : ℕ) {X : Type₀} (a : S₊ n → X) (d : Dim.Dimension ℓ-zero n X) where
        K = coHomK (suc n)
        abstract
          factor : (g : P.cofib a → K) → T.∥ Σ[ h ∈ (Susp (S₊ n) → K) ]
            ((x : P.cofib a) → g x ≡ h (collapse x)) ∥₁
          factor g = T.map build (d (λ x → g (P.inr x) ≡ 0ₖ (suc n))
            (λ _ → isConnectedPath (suc n) (isConnectedKn n) _ _))
            where
            module H (p : (x : X) → g (P.inr x) ≡ 0ₖ (suc n)) where
              h : Susp (S₊ n) → K
              h north = g (P.inl tt)
              h south = 0ₖ (suc n)
              h (merid z i) = (cong g (P.push z) ∙ p (a z)) i
              agree : (x : P.cofib a) → g x ≡ h (collapse x)
              agree (P.inl tt) = refl
              agree (P.inr x) = p x
              agree (P.push z i) j = compPath-filler (cong g (P.push z)) (p (a z)) j i
            build : ((x : X) → g (P.inr x) ≡ 0ₖ (suc n)) →
              Σ[ h ∈ (Susp (S₊ n) → K) ] ((x : P.cofib a) → g x ≡ h (collapse x))
            build p = H.h p , H.agree p

      module Pull {A R : Type₀} (read : A → R) (c : isConnectedFun 12 read)
        (ann : (x : coHom 10 R) → pos 5 ℤ[ coHomGr 10 R ]· x ≡ 0ₕ 10) where
        abstract
          kills : (g : A → coHomK 10) → pos 5 ℤ[ coHomGr 10 A ]· ST.∣ g ∣₂ ≡ 0ₕ 10
          kills g = cong (pos 5 ℤ[ coHomGr 10 A ]·_) (cong ST.∣_∣₂ (sym (Iso.sec d g)))
            ∙ sym (homPresℤ· (coHomMorph 10 read) ST.∣ Iso.inv d g ∣₂ (pos 5))
            ∙ cong (coHomFun 10 read) (ann ST.∣ Iso.inv d g ∣₂)
            where
            d : Iso (R → coHomK 10) (A → coHomK 10)
            d = elim.isIsoPrecompose read 12 (λ _ → coHomK 10 , Tr.isOfHLevelTrunc 12) c

    module Top {X A R : Type₀} (a : S₊ 8 → X) (d : Dim.Dimension ℓ-zero 8 X)
      (w : S₊ 9 → P.cofib a) (incl : P.cofib w → A)
      (r : A → S₊ 10) (extends : (z : P.cofib w) → r (incl z) ≡ collapse z)
      (read : A → R) (c : isConnectedFun 12 read)
      (ann : (x : coHom 10 R) → pos 5 ℤ[ coHomGr 10 R ]· x ≡ 0ₕ 10) where
      private
        U : coHom 9 (S₊ 9)
        U = ST.∣ Tr.∣_∣ₕ ∣₂
        m = pos 5 ℤ[ coHomGr 9 (S₊ 9) ]· U
        module D = B.On 8 w
        open S.On 8 (S₊ 9) using (up)
        t : A → coHomK 10
        t = up Tr.∣_∣ₕ ∘ r
        abstract
          zero : fst D.δ m ≡ 0ₕ 10
          zero = homPresℤ· D.δ U (pos 5)
            ∙ cong (pos 5 ℤ[ coHomGr 10 (P.cofib w) ]·_)
              (cong ST.∣_∣₂ (funExt λ z → cong (up Tr.∣_∣ₕ) (sym (extends z))))
            ∙ sym (homPresℤ· (coHomMorph 10 incl) ST.∣ t ∣₂ (pos 5))
            ∙ cong (coHomFun 10 incl) (Pull.kills read c ann t)

      abstract
        lift-five : T.∥ Σ[ y ∈ coHom 9 (S₊ 9) ] coHomFun 9 (collapse ∘ w) y ≡ m ∥₁
        lift-five = T.rec T.squash₁ (λ { (g , p) → T.map (λ { (h , e) →
          ST.∣ h ∣₂ , cong ST.∣_∣₂ (funExt λ x → sym (e (w x))) ∙ p })
          (Through.factor 8 a d g) }) (D.exact m zero)

private
  module PrimeFive where
    -- The orientation of the attaching sphere is immaterial.
    open import Cubical.Foundations.Prelude
    open import Cubical.Data.Nat using (ℕ; suc; zero; znots; snotz; injSuc)
    import Cubical.Data.Nat as N
    open import Cubical.Data.Int using (ℤ; abs; abs·; _·_; pos)
    open import Cubical.Data.Sum.Base using (_⊎_; inl; inr)
    import Cubical.Data.Empty as E

    private
      large : {k : ℕ} → 6 N.+ k ≡ 5 → E.⊥
      large p = snotz (injSuc (injSuc (injSuc (injSuc (injSuc p)))))

      small : (k d : ℕ) → k N.· d ≡ 5 → (d ≡ 1) ⊎ (d ≡ 5)
      small zero d p = E.rec (znots p)
      small (suc k) zero p = E.rec (znots (N.·-comm 0 (suc k) ∙ p))
      small (suc k) 1 p = inl refl
      small 1 d p = inr (sym (N.+-zero d) ∙ p)
      small 2 2 p = E.rec (znots (injSuc (injSuc (injSuc (injSuc p)))))
      small (suc (suc (suc k))) 2 p = E.rec (large p)
      small (suc (suc k)) 3 p = E.rec (large p)
      small (suc (suc k)) 4 p = E.rec (large p)
      small (suc (suc k)) 5 p = inr refl
      small (suc (suc k)) (suc (suc (suc (suc (suc (suc d)))))) p = E.rec (large p)

    abstract
      divisor : (k d : ℤ) → k · d ≡ pos 5 → (abs d ≡ 1) ⊎ (abs d ≡ 5)
      divisor k d p = small (abs k) (abs d) (sym (abs· k d) ∙ cong abs p)

private
  module ConeDegree where
    -- If the pullback hits five and the attaching map admits no left
    -- inverse, then its absolute degree is exactly five.
    open import Cubical.Foundations.Prelude hiding (Lift)
    open import Cubical.Foundations.Pointed
    open import Cubical.Data.Int.Base using (ℤ; pos; abs; _·_)
    open import Cubical.Data.Nat using (ℕ)
    open import Cubical.Data.Sum.Base using (_⊎_; inl; inr)
    import Cubical.Data.Empty as E
    open import Cubical.HITs.Sn using (S₊; S₊∙; ptSn; isConnectedPathSⁿ)
    import Cubical.HITs.Truncation as Tr
    import Cubical.HITs.SetTruncation as ST
    import Cubical.HITs.PropositionalTruncation as T
    open import Cubical.Homotopy.Connected using (isConnectedSubtr)
    open import Cubical.Homotopy.Group.PinSn using (πₙ'Sⁿ-gen-by-idfun)
    open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
    open import StemSeven.ConeFactor using (module Read)
    open import StemSeven.ConeFive using (Lift; Pull)
    open import StemSeven.ConeDivisor using (module Sphere)
    open import StemSeven.MooreTop using (D; unit; Degree)
    open PrimeFive using (divisor)

    private
      NoInverse : (S₊ 9 → S₊ 9) → Type₀
      NoInverse v = (h : S₊ 9 → S₊ 9) → ((x : S₊ 9) → h (v x) ≡ x) → E.⊥

      abstract
        divides : (m : ℕ) (f : S₊∙ 9 →∙ S₊∙ 9) (d : ℤ) →
          ST.∣ f ∣₂ ≡ d ℤ[ D ]· unit → Pull m (fst f) →
          T.∥ Σ[ k ∈ ℤ ] k · d ≡ pos m ∥₁
        divides m f d p = T.map λ { (a , q) →
          let r = Read.factor 8 m f a q in
          fst r , Sphere.product 8 (pos m) (fst r) d ST.∣ f ∣₂ (snd r) p }

        exact : (f : S₊∙ 9 →∙ S₊∙ 9) (d : ℤ) →
          ST.∣ f ∣₂ ≡ d ℤ[ D ]· unit → NoInverse (fst f) →
          (abs d ≡ 1) ⊎ (abs d ≡ 5) → Degree f 5
        exact f d p no (inr q) = d , q , p
        exact f d p no (inl q) = E.rec (T.rec E.isProp⊥ (λ e → no (fst f)
          (λ x → cong (λ g → fst g x) e)) (Sphere.involution 8 f d p q))

        based : (f : S₊∙ 9 →∙ S₊∙ 9) → Lift (fst f) → NoInverse (fst f) → T.∥ Degree f 5 ∥₁
        based f w no = let r = πₙ'Sⁿ-gen-by-idfun 8 ST.∣ f ∣₂ in
          T.map (λ { (k , p) → exact f (fst r) (snd r) no (divisor k (fst r) p) })
            (divides 5 f (fst r) (snd r) w)

    abstract
      degree : (v : S₊ 9 → S₊ 9) → Lift v →
        ((h : S₊ 9 → S₊ 9) → ((x : S₊ 9) → h (v x) ≡ x) → E.⊥) →
        T.∥ Σ[ p ∈ v (ptSn 9) ≡ ptSn 9 ] Degree (v , p) 5 ∥₁
      degree v w no = Tr.rec {n = 1} T.squash₁ (λ p →
        T.map (p ,_) (based (v , p) w no))
        (fst (isConnectedSubtr 1 8 (isConnectedPathSⁿ 8 (v (ptSn 9)) (ptSn 9))))

-- Exact last degree and readout, with no choice of bundle charts.
open import Cubical.Foundations.Prelude
import Cubical.HITs.Pushout as P
import Cubical.HITs.PropositionalTruncation as T
open import StemSeven.MooreJamesCell using (R)
open import StemSeven.MooreJamesGysin using (annihilate)
open import StemSeven.CellChain
open import StemSeven.JamesChain using (stages)
open ChainReading using (module For)
open import StemSeven.MooreReadout using (TowerTest)

import StemSeven.ConeFive as F

module Final (t : Chain R) where
  open On t
  open For t
  abstract
    multiple : F.Lift w
    multiple = TopRestriction.Top.lift-five a₈ dim a₉ P.inr r extends read connected annihilate

    degree-five : T.∥ Input ∥₁
    degree-five = ConeDegree.degree w multiple (TopObstruction.On.no-inverse t)

    readout : TowerTest
    readout = build degree-five

abstract
  tower : TowerTest
  tower = T.rec T.squash₁ Final.readout stages
