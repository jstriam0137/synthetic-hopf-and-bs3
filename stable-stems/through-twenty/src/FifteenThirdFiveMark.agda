{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module FifteenThirdFiveMark where

-- Orient π₁₈(S³)[5] independently of the incidence model. Extend
-- α₁(3) on the loop side over M(ℤ/5,9), then evaluate on the Moore
-- class projecting to 48σ₉. A section of a mod-five comparison
-- detects the resulting element for every choice of extension.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
import Cubical.HITs.SetTruncation as S

private module ThirdLoopPower where
  -- The power map on ΩS³ multiplies every positive homotopy group
  -- by the same integer. Use the existing adjoint normalization.
  open import Cubical.Foundations.GroupoidLaws using (rUnit)
  open import Cubical.Foundations.Isomorphism using (isoFunInjective)
  open import Cubical.Data.Nat.Base using (ℕ; suc; zero)
  open import Cubical.Data.Int.Base using (pos)
  open import Cubical.HITs.Sn.Base using (S₊∙)
  open import Cubical.Homotopy.Loopspace using (Ω)
  open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom)
  import Cubical.Algebra.Group.Morphisms
  open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
  open import StemSeven.ProjectiveExtension using (power)
  open import StemSeven.SphereAction using (scale; module Read)
  open import SevenFibreHopf using (module Adj)

  Loops = Ω (S₊∙ 3)
  pow : ℕ → Loops →∙ Loops
  fst (pow n) = power n
  snd (pow zero) = refl
  snd (pow (suc n)) = cong (refl ∙_) (snd (pow n)) ∙ sym (rUnit refl)

  module At (i : ℕ) where
    module A = Adj (S₊∙ 2) i
    G = π'Gr i Loops
    H = π'Gr (suc i) (S₊∙ 3)
    times : ℕ → Cubical.Algebra.Group.Morphisms.GroupHom G G
    times n = π'∘∙Hom i (pow n)

    abstract
      action : (n : ℕ) (u : fst G) → fst (times n) u ≡ pos n ℤ[ G ]· u
      action n = S.elim (λ _ → S.isSetPathImplicit) λ u →
        isoFunInjective (fst A.adj) (fst (times n) S.∣ u ∣₂) (pos n ℤ[ G ]· S.∣ u ∣₂) (sym (Read.pointed i (pow n ∘∙ u))
          ∙ scale i n (fst u) ∙ cong (pos n ℤ[ H ]·_) (Read.pointed i u)
          ∙ sym (homPresℤ· A.up S.∣ u ∣₂ (pos n)))

private module FifteenMooreReadout where
  -- The marked fifth-primary class on S³ is adjoint to evaluation on
  -- the order-five class of M(ℤ/5,9). Its bottom map is the same α
  -- as in the marked fourteenth diagonal.

  open import Cubical.Data.Int.Base using (pos)
  open import Cubical.HITs.Sn.Base using (S₊∙)

  private module MoorePowerReadout where
    -- Evaluate a p-torsion Moore class against extensions of a generator
    -- of πᵢ(ΩS³)[p]. Only the next group needs to be killed by a number
    -- coprime to p. A vanishing value forces all such evaluations to vanish.
    open import Cubical.Data.Nat.Base using (ℕ; suc)
    import Cubical.HITs.PropositionalTruncation as T
    open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom; 1π')
    open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
    open import StemSeven.TorsionTransfer using (Inverse)
    open import ThreeByThree using (send; Period)
    open ThirdLoopPower using (Loops; pow; module At)
    import MooreExtensionValue
    open S using (∣_∣₂)

    module Read (i j p k : ℕ) (g : S₊∙ (suc i) →∙ S₊∙ (suc i))
      (degree : ∣ g ∣₂ ≡ pos p ℤ[ π'Gr i (S₊∙ (suc i)) ]· ∣ idfun∙ _ ∣₂)
      (coprime : Inverse p k)
      (kill : (w : fst (π'Gr (suc i) Loops)) → Period k (π'Gr (suc i) Loops) w) where
      module M = MooreExtensionValue.At i p g degree
      module X = M.Into Loops
      module Low = At i using (G; action)
      module High = At j using (G; action; times)
      open M using (Y)
      L = Low.G
      G = High.G

      module Mark (α : fst L) (order : Period p L α)
        (generate : (x : fst L) → Period p L x → Σ[ n ∈ ℕ ] pos n ℤ[ L ]· α ≡ x)
        (u : fst (π'Gr j Y)) (period : Period p (π'Gr j Y) u) where

        private
          module P = X.Along (pow k) (λ w → At.action (suc i) k w ∙ kill w) using (module On)

        eval : (Y →∙ Loops) → fst G
        eval f = fst (π'∘∙Hom j f) u

        private
          -- Divide by k on p-torsion to recover the actual evaluation.
          normalize : fst G → fst G
          normalize = pos (fst coprime) ℤ[ G ]·_

          module AtBottom (x : fst L) (t : Period p L x) where
            module D = P.On.Evaluate x t j u using (formula; value)
            result = normalize D.value
            abstract
              computes : (f : Y →∙ Loops) → ∣ f ∘∙ M.i ∣₂ ≡ x → result ≡ eval f
              computes f a = cong normalize (D.formula f a ∙ High.action k (eval f))
                ∙ snd coprime G (eval f) (send {n = p} (π'∘∙Hom j f) u period)

        open AtBottom α order public using () renaming (result to value; computes to formula)

        abstract
          torsion : Period p G value
          torsion = T.rec (S.squash₂ _ _) (λ { (f , e) →
            cong (pos p ℤ[ G ]·_) (formula f e) ∙ send {n = p} (π'∘∙Hom j f) u period })
            (X.extend α order)

        private
          abstract
            scaled : (f : Y →∙ Loops) (n : ℕ) →
              eval (pow n ∘∙ f) ≡ pos n ℤ[ G ]· eval f
            scaled f n = commute u ∙ High.action n (eval f)
              where
              commute : (v : fst (π'Gr j Y)) → fst (π'∘∙Hom j (pow n ∘∙ f)) v ≡
                fst (High.times n) (fst (π'∘∙Hom j f) v)
              commute = S.elim (λ _ → S.isSetPathImplicit) λ h → cong ∣_∣₂ (∘∙-assoc (pow n) f h)

            compare : (f v : Y →∙ Loops) → ∣ f ∘∙ M.i ∣₂ ≡ ∣ v ∘∙ M.i ∣₂ →
              eval f ≡ eval v
            compare f v e = sym (D.computes f refl) ∙ D.computes v (sym e)
              where
              module D = AtBottom ∣ f ∘∙ M.i ∣₂ (X.restrict f)

        abstract
          detects : value ≡ 1π' _ → (v : Y →∙ Loops) → eval v ≡ 1π' _
          detects z v = let n , h = generate ∣ v ∘∙ M.i ∣₂ (X.restrict v) in
            T.rec (S.squash₂ _ _) (λ { (f , a) →
              compare v (pow n ∘∙ f) (sym (cong ∣_∣₂ (∘∙-assoc (pow n) f M.i)
                ∙ Low.action n ∣ f ∘∙ M.i ∣₂ ∙ cong (pos n ℤ[ L ]·_) a ∙ h))
              ∙ scaled f n ∙ cong (pos n ℤ[ G ]·_) (sym (formula f a) ∙ z) ∙ rUnitℤ· G (pos n) })
              (X.extend α order)

  private module MooreSpanReadout where
    -- Transfer a Moore class through a span Y ← X → D. The left map
    -- only needs a division lift on the bottom cell, the right at
    -- the tested degree. A p-reduced target prevents disappearance.
    open import Cubical.Data.Nat.Base using (ℕ; suc)
    import Cubical.HITs.PropositionalTruncation as T
    import Cubical.Data.Empty
    open import Cubical.Relation.Nullary using (¬_)
    open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom; 1π')
    open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
    open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupHom; isInKer)
    open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
    open import MultipleLift using (Divides)
    open import PrimeTransfer using (Reduced)
    open import ThreeByThree using (Period)
    import MooreLiftRetraction
    open S using (∣_∣₂)

    module At (m n p : ℕ) (g : S₊∙ (suc m) →∙ S₊∙ (suc m))
      (degree : ∣ g ∣₂ ≡ pos p ℤ[ π'Gr m (S₊∙ (suc m)) ]· ∣ idfun∙ _ ∣₂) where
      module A = MooreLiftRetraction.At m p g degree using (module Along; module M)
      open A.M using (Y)
      G = π'Gr n Y

      module Along {X D : Pointed₀} {B : Group₀} (q : X →∙ Y) (f : X →∙ D)
        (low : Divides p (π'∘∙Hom m q)) (kill : (w : fst (π'Gr (suc m) Y)) → w ≡ 1π' _)
        (h : GroupHom (π'Gr n X) B) (high : Divides p h)
        (read : GroupHom (π'Gr n D) B)
        (natural : (x : fst (π'Gr n X)) → fst h x ≡ fst read (fst (π'∘∙Hom n f) x)) where
        private
          module R = A.Along q low kill
          l = π'∘∙Hom n q

          abstract
            compose : (s : Y →∙ X) (v : fst G) → fst (π'∘∙Hom n (f ∘∙ s)) v ≡
              fst (π'∘∙Hom n f) (fst (π'∘∙Hom n s) v)
            compose s = S.elim (λ _ → S.isSetPathImplicit) λ u → cong ∣_∣₂ (∘∙-assoc f s u)

        abstract
          transfer : Reduced p G → (u : fst G) → Period p G u → ¬ (u ≡ 1π' _) →
            T.∥ Σ[ v ∈ (Y →∙ D) ] ¬ isInKer read (fst (π'∘∙Hom n v) u) ∥₁
          transfer small u period live = T.map (λ { (s , e) → f ∘∙ s , (λ z →
            detect (fst (π'∘∙Hom n s) u) (R.split n u s e)
              (natural _ ∙ cong (fst read) (sym (compose s u)) ∙ z)) }) R.section
            where
            detect : (x : fst (π'Gr n X)) → fst l x ≡ u → ¬ isInKer h x
            detect x t z = T.rec (Cubical.Data.Empty.isProp⊥) (λ { (w , a , _) →
              let b = sym (homPresℤ· l w (pos p)) ∙ cong (fst l) a ∙ t
              in live (sym b ∙ small (fst l w) (cong (pos p ℤ[ G ]·_) b ∙ period)) })
              (high x (GroupStr.1g (snd B)) (rUnitℤ· B (pos p) ∙ sym z))

  open import Cubical.Foundations.Equiv using (invEq)
  open import Cubical.Foundations.Isomorphism using (isoFunInjective)
  open import Cubical.Data.Nat.Base using (ℕ)
  open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom; π'-comm; 1π')
  open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupEquiv)
  open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
  open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
  open import StemSeven.Cyclic120 using (module Chart)
  open import StemSeven.TorsionTransfer using (module Torsion; inverse)
  open import StemThree.TwoPrimaryReadout using (multiply)
  open import ThreeByThree using (send; Period)
  open import SevenFibreHopf using (module Adj)
  open ThirdLoopPower using (Loops)
  import MooreCyclic
  import MooreOddNext

  open IsGroupHom

  module M = MooreCyclic.Model 7 5
  module Span = MooreSpanReadout.At 8 16 5 M.g M.U.suspended
  module A = Adj (S₊∙ 2) 9
  module B = Adj (S₊∙ 2) 16 using (adj; up)
  Y = M.Y
  G = π'Gr 17 (S₊∙ 3)
  L = π'Gr 8 Loops
  H = π'Gr 16 Y

  module Given (input : GroupEquiv (ℤGroup/ 15) L)
    (first : GroupEquiv (ℤGroup/ 2) (π'Gr 9 (S₊∙ 9)))
    (eleven : GroupEquiv (ℤGroup/ 2) (π'Gr 10 (S₊∙ 3))) where
    private
      module Next = MooreOddNext.At 7 4 (7 , refl) (6 , refl) (7 , refl) (6 , refl)
        (inverse 2 5 1 2 refl) using (zero)
      module Input = Chart 14 L input using (divide; generates; generator; period)
      scale = Torsion.scale L (π'-comm 7 {A = Loops}) 3
    α = fst scale Input.generator

    abstract
      zero : (w : fst (π'Gr 9 Y)) → w ≡ 1π' _
      zero = Next.zero (Chart.period 1 _ first)

    private
      abstract
        twice : (w : fst (π'Gr 9 Loops)) → Period 2 (π'Gr 9 Loops) w
        twice w = isoFunInjective (fst A.adj) _ _ (homPresℤ· A.up w (pos 2)
          ∙ Chart.period 1 _ eleven (fst A.up w) ∙ sym (pres1 (snd A.up)))

        order : Period 5 L α
        order = sym (multiply L Input.generator 5 3) ∙ Input.period Input.generator

        generate : (x : fst L) → Period 5 L x → Σ[ n ∈ ℕ ] pos n ℤ[ L ]· α ≡ x
        generate x t = let y , r = Input.divide 4 3 refl x t
                           k = fst (invEq (fst input) y)
          in k , sym (homPresℤ· scale Input.generator (pos k))
            ∙ cong (fst scale) (Input.generates y) ∙ r

      module R = MoorePowerReadout.Read 8 16 5 2 M.g M.U.suspended (inverse 5 2 3 1 refl) twice

    module At (u : fst H) (p : Period 5 H u) where
      module Test = R.Mark α order generate u p using (detects; formula; torsion; value)
      value = fst B.up Test.value
      abstract
        torsion : Period 5 G value
        torsion = send {n = 5} B.up Test.value Test.torsion

        detects : value ≡ 1π' _ → (v : Y →∙ Loops) → fst B.up (fst (π'∘∙Hom 16 v) u) ≡ 1π' _
        detects z v = cong (fst B.up) (Test.detects
          (isoFunInjective (fst B.adj) _ _ (z ∙ sym (pres1 (snd B.up)))) v)
          ∙ pres1 (snd B.up)

        formula : (v : Y →∙ Loops) → S.∣ v ∘∙ R.M.i ∣₂ ≡ α →
          value ≡ fst B.up (fst (π'∘∙Hom 16 v) u)
        formula v e = cong (fst B.up) (Test.formula v e)

open import Cubical.Foundations.Equiv using (invEq; retEq)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Fin.Base using (fone; fzero; fzero≠fone)
import Cubical.Data.Empty as Empty
open import Cubical.Relation.Nullary using (¬_)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.Truncation as Tr
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.Group.Base using (π'∘∙Hom; 1π')
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.Group.Subgroup using (kerGroup≡)
open import StemSeven.SphereAction using (module Read)
open import StableStems.ClassicalLow using (first)
open import LowClassification using (eleven-three)
open import FifteenCirclePrimes using (comm)
open FifteenMooreReadout using (module Given; module Span; module B; Y)
open import FourteenThirdFiveMark using (input)
import FifteenCircleFive as Five
import PrimeCofibreTransfer as Transfer
import NineIncidence as Nine
import OrderFiveMark

module Bottom = Given input (first 6) eleven-three using (module At; zero; α)
u = fst (fst Five.moore) fone
module Test = Bottom.At (fst u) (snd u) using (detects; formula; torsion; value)
open Test public using (value; torsion; formula)
open Bottom public using (α)

private
  abstract
    live : ¬ (fst u ≡ 1π' _)
    live h = let e = fst Five.moore in
      fzero≠fone {k = 3} (sym (retEq e fzero) ∙ cong (invEq e)
        (IsGroupHom.pres1 (snd Five.moore) ∙ sym (kerGroup≡ Five.M.X.scale h)) ∙ retEq e fone)

  module At (s : Nine.Model) where
    module A = Five.At s

    module V = Read.Along 16 A.X A.h using (natural; normalize)

    abstract
      natural : (x : fst A.Z) → fst A.g x ≡ fst B.up (fst (π'∘∙Hom 16 V.normalize) x)
      natural = S.elim (λ _ → S.isSetPathImplicit) λ v →
        sym (A.R.natural ((A.f , refl) ∘∙ v)) ∙ V.natural v

    module Over (w : A.F.Supported) (e : fst w (pt A.X) ≡ pt Y) where
      private
        q = fst w
        conn : isConnectedFun 4 q
        conn = isConnectedFunCancel' q (λ _ → tt) 4 (isConnected→isConnectedFun 5 A.support)
          (isConnected→isConnectedFun 4 A.J.A₅.next)
        module L = Transfer.On 5 5 (q , e) (isConnectedSubtr 3 2 A.support) (conn (pt Y)) (snd w)
          using (divide)
        module R = Span.Along (q , e) V.normalize L.divide Bottom.zero A.g A.lift-g B.up natural

      abstract
        contradiction : ¬ (value ≡ 1π' _)
        contradiction z = T.rec Empty.isProp⊥ (λ { (v , nz) → nz (Test.detects z v) })
          (R.transfer Five.Read.reduced (fst u) (snd u) live)

    abstract
      nonzero : ¬ (value ≡ 1π' _)
      nonzero z = T.rec {A = A.F.Supported} Empty.isProp⊥ (λ w →
        Tr.rec Empty.isProp⊥ (λ e → Over.contradiction w e z)
          (fst (isConnectedPath 1 (isConnectedSubtr 2 3 A.support) (fst w (pt A.X)) (pt Y))))
        (A.J.B₅.retain 5 A.small)

abstract
  nonzero : ¬ (value ≡ 1π' _)
  nonzero z = T.rec {A = Nine.Model} Empty.isProp⊥ (λ s → At.nonzero s z) Nine.stages

module Mark = OrderFiveMark.At comm value torsion nonzero
module Marked = Mark.From Five.chart using (at-one; chart)
open Marked public using (chart; at-one)
