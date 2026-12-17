{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module RimTen where

private
  module RimProjection where
    -- The image of the Whitehead square in the quaternionic coordinate
    -- is multiplication by ±2 in every degree on suspended arguments.
    open import Cubical.Foundations.Prelude
    open import Cubical.Foundations.Pointed using (_→∙_; _∘∙_; idfun∙; ∘∙-idˡ)
    open import Cubical.Foundations.Equiv using (invEq; secEq; retEq)
    open import Cubical.Data.Nat.Base using (ℕ; suc) renaming (_·_ to _*_)
    open import Cubical.Data.Int using (ℤ; pos; abs; abs·)
    import Cubical.Data.Nat as Nat
    open import Cubical.Algebra.Group.Instances.Int using (ℤGroup)
    open import Cubical.HITs.Sn.Base using (S₊∙)
    open import Cubical.HITs.SetTruncation as ST using (∣_∣₂)
    open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'∘∙Hom; 1π')
    open import Cubical.Homotopy.Group.PinSn using (πₙ'Sⁿ-gen-by-idfun)
    open import Cubical.Homotopy.Group.SuspensionMap using (suspMap; suspMapπ'Hom)
    open import Cubical.Homotopy.HopfInvariant.Homomorphism using (GroupHom-HopfInvariant-π')
    open import Cubical.Algebra.Group.Base using (GroupStr)
    open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupHom)
    open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom; GroupEquiv→GroupHom; invGroupEquiv; makeIsGroupHom)
    open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; ℤ·≡·)
    open import HopfKernel.Brunerie using (module Quaternionic)
    open import HopfKernel.WhiteheadSquare using (module Four)
    open import QuaternionicAxes using (q)
    open import CayleyDicksonPointedProjection as Hopf using ()
    open Hopf.Q using () renaming (fibre-merely-pointed-sphere to chart)
    open import CellObstruction using (module Arithmetic)
    open import HopfLiftDesuspension using (suspend-composite-at)
    import UnstableQuaternion as Split
    import StemSeven.JamesSuspension as S
    import StemSeven.EtaPre as Pre
    open import Cubical.Foundations.GroupoidLaws using (cong-∙∙; rUnit; lUnit)
    open import Cubical.Foundations.Function using (_∘_)
    open import Cubical.HITs.Wedge using (fold⋁)
    open import Cubical.HITs.Sn using (σS; sphereConnected)
    open import Cubical.HITs.Sn.Multiplication using (sphere→Join)
    open import Cubical.HITs.Join using (join; inl; inr; push)
    open import Cubical.Homotopy.Whitehead using ([_∣_]-pre)
    open import Cubical.Homotopy.Connected using (isConnectedSubtr)
    open import SuspendedClasses using (pointed)
    open import RimSphere using (module M)

    private
      open IsGroupHom
      module W = Quaternionic
      module P = Split.Given q chart 5
      H = GroupHom-HopfInvariant-π' 2
      Q = ∣ q ∣₂

      -- Compute only the absolute value of the top coefficient of w₄.
      abstract
        coordinates : Σ[ n ∈ ℤ ] Σ[ d ∈ π' 6 (S₊∙ 3) ]
          GroupStr._·_ (snd W.G) (n ℤ[ W.G ]· Q) (fst S.first d) ≡ W.square
        coordinates = let
            a = invEq (fst P.splitting) W.square
            deg = πₙ'Sⁿ-gen-by-idfun 6 (fst a)
            n = fst deg
          in n , snd a , cong (λ z → GroupStr._·_ (snd W.G) z (fst S.first (snd a)))
            (cong (n ℤ[ W.G ]·_) (sym (cong ∣_∣₂ (∘∙-idˡ q)))
            ∙ sym (homPresℤ· P.post ∣ idfun∙ (S₊∙ 7) ∣₂ n) ∙ cong (fst P.post) (sym (snd deg)))
            ∙ sym (P.formula (fst a) (snd a)) ∙ secEq (fst P.splitting) W.square

      module Compute (k : ℤ) (d₀ : π' 6 (S₊∙ 3))
        (expression : GroupStr._·_ (snd W.G) (k ℤ[ W.G ]· Q) (fst S.first d₀) ≡ W.square) where
        weight : abs k ≡ 2
        weight = sym (Nat.·-identityʳ (abs k)) ∙ cong (abs k *_) (sym (S.unit q chart))
          ∙ sym (abs· k (fst H Q)) ∙ cong abs (ℤ·≡· k (fst H Q) ∙ sym (homPresℤ· H Q k)
            ∙ sym (cong₂ (GroupStr._·_ (snd ℤGroup))
              refl (S.first-invariant d₀) ∙ GroupStr.·IdR (snd ℤGroup) _)
            ∙ sym (pres· (snd H) (k ℤ[ W.G ]· Q) (fst S.first d₀)) ∙ cong (fst H) expression) ∙ Four.whitehead-invariant

      module Result = Compute (fst coordinates) (fst (snd coordinates)) (snd (snd coordinates))

      pre = [_∣_]-pre {n = 3} {m = 3} (idfun∙ W.X) (idfun∙ W.X)
      fold-to-pre : (x : join (Cubical.HITs.Sn.S₊ 3) (Cubical.HITs.Sn.S₊ 3))
        → fold⋁ (M.J₂.W x) ≡ fst pre x
      fold-to-pre (inl x) = refl
      fold-to-pre (inr x) = refl
      fold-to-pre (push a b i) j = helper j i
        where
        helper : cong (fold⋁ ∘ M.J₂.W) (push a b) ≡ (σS b ∙ refl) ∙ σS a ∙ refl
        helper = cong-∙∙ fold⋁ _ _ _ ∙ doubleCompPath≡compPath _ _ _
          ∙ cong₂ _∙_ (rUnit _) (sym (lUnit (σS a)) ∙ rUnit (σS a))

    module At (n : ℕ) where
      B = π'Gr (suc n) (S₊∙ 7)
      G = π'Gr (suc n) (S₊∙ 4)
      D = π'Gr n (S₊∙ 3)
      E = suspMapπ'Hom {A = S₊∙ 3} n
      rise = suspMapπ'Hom {A = S₊∙ 6} n
      post = π'∘∙Hom (suc n) W.w
      module A = Split.Given q chart n
      module U = GroupStr (snd B)
      module Y = GroupStr (snd D)
      e = fst A.splitting
      top : GroupHom G B
      top = compGroupHom (GroupEquiv→GroupHom (invGroupEquiv A.splitting))
        (fst , makeIsGroupHom (λ _ _ → refl))

      abstract
        tail : (d : fst D) → invEq e (fst E d) ≡ (U.1g , d)
        tail d = cong (invEq e) (sym (A.formula U.1g d
          ∙ cong (λ x → GroupStr._·_ (snd G) x (fst E d)) (pres1 (snd A.post))
          ∙ GroupStr.·IdL (snd G) _)) ∙ retEq e _

        compare : (x : fst B) →
          fst (M.Q.fib→A (suc n)) (fst (π'∘∙Hom (suc n) M.rim) x) ≡ fst post x
        compare = ST.elim (λ _ → ST.isSetPathImplicit) λ u →
          pointed (isConnectedSubtr 3 2 (sphereConnected 4)) _ _ (funExt λ s →
            fold-to-pre (sphere→Join 3 3 (fst u s)))

      private
        k = fst coordinates
        d₀ = fst (snd coordinates)
        expression = snd (snd coordinates)
        abstract
          low : (v : S₊∙ (suc n) →∙ S₊∙ 6) →
            fst top (fst (Pre.With.At.by v (S₊∙ 4)) (fst S.first d₀)) ≡ U.1g
          low v = helper d₀
            where
            helper : (d : π' 6 (S₊∙ 3)) →
              fst top (fst (Pre.With.At.by v (S₊∙ 4)) (fst S.first d)) ≡ U.1g
            helper = ST.elim (λ _ → ST.isSetPathImplicit) λ u →
              cong (fst top) (sym (cong ∣_∣₂ (suspend-composite-at 5 n u v)))
                ∙ cong fst (tail ∣ u ∘∙ v ∣₂)

          high : (x : fst B) → fst top (fst A.post x) ≡ x
          high x = cong (fst top) (sym (A.formula x Y.1g
            ∙ cong (GroupStr._·_ (snd G) (fst A.post x)) (pres1 (snd E))
            ∙ GroupStr.·IdR (snd G) _)) ∙ cong fst (retEq e _)

          on-susp : (x : π' (suc n) (S₊∙ 6)) →
            fst top (fst post (fst rise x)) ≡ k ℤ[ B ]· fst rise x
          on-susp = ST.elim (λ _ → ST.isSetPathImplicit) λ v →
            let r = Pre.With.At.by v (S₊∙ 4)
                h = compGroupHom r top in
            cong (fst h) (sym expression) ∙ pres· (snd h) _ _
            ∙ cong₂ U._·_ (homPresℤ· h Q k ∙ cong (k ℤ[ B ]·_) (high ∣ suspMap n v ∣₂)) (low v)
            ∙ U.·IdR _

      abstract
        twice : (v : π' (suc n) (S₊∙ 6)) →
          fst top (fst post (fst rise v)) ≡ U.1g → pos 2 ℤ[ B ]· fst rise v ≡ U.1g
        twice v p = cong (λ t → pos t ℤ[ B ]· fst rise v) (sym Result.weight)
          ∙ Arithmetic.positive B _ k (sym (on-susp v) ∙ p)

private
  module RimDegree where
    -- The first coordinate of the relative quotient is an integer.
    -- A sufficiently connected bottom sphere survives eight suspensions,
    -- and the quotient itself is in the Freudenthal range.
    open import Cubical.Foundations.Prelude
    open import Cubical.Foundations.Pointed
    open import Cubical.Foundations.Function using (_∘_)
    open import Cubical.Foundations.Isomorphism using (Iso)
    open import Cubical.Data.Nat using (ℕ; suc)
    open import Cubical.Data.Int.Base using (pos)
    open import Cubical.Data.Int.Properties using (·Comm; ·suc→0)
    open import Cubical.HITs.Sn using (S₊∙; sphereConnected)
    open import Cubical.HITs.Susp using (Susp^'; Susp∙; toSuspPointed; north)
    import Cubical.HITs.PropositionalTruncation as T
    import Cubical.HITs.SetTruncation as ST
    import Cubical.HITs.Truncation as Tr
    open import Cubical.Homotopy.Connected
    open import Cubical.Homotopy.Freudenthal using (isConnectedσ)
    open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom; π'Iso; 1π')
    open import Cubical.Homotopy.Group.PinSn using (πₙ'Sⁿ≅ℤ)
    open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
    open import Cubical.Algebra.Group.Morphisms
    open import Cubical.Algebra.Group.MorphismProperties
    open import Cubical.Algebra.Group.Instances.Int using (ℤGroup)
    open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; ℤ·≡·)
    open import StemSeven.NineRunExcision using (up; c-up; cf-up)
    open import HopfKernel.AttachmentKernel using (post-surjective; post-injective)
    open import SuspendedClasses using (step)
    import QuaternionicAxes as Axis
    import RimSphere as R

    G = π'Gr 9 R.Q

    private
      open IsGroupHom
      module Integer (D : Group₀) (e : GroupIso D ℤGroup) where
        z = GroupIso→GroupHom e
        abstract
          cancel : (n : ℕ) (x : fst D) → pos (suc n) ℤ[ D ]· x ≡ GroupStr.1g (snd D) →
            x ≡ GroupStr.1g (snd D)
          cancel n x p = sym (Iso.ret (fst e) x) ∙ cong (Iso.inv (fst e))
            (·suc→0 (fst z x) n (·Comm _ _ ∙ ℤ·≡· (pos (suc n)) _
              ∙ sym (homPresℤ· z x (pos (suc n))) ∙ cong (fst z) p ∙ pres1 (snd z))
              ∙ sym (pres1 (snd z))) ∙ Iso.ret (fst e) _

      Y = Susp∙ (Susp^' 7 (typ R.W))
      d = fst Axis.b ∘ fst (toSuspPointed (S₊∙ 3))
      pushed : S₊∙ 11 →∙ Y
      pushed = up 8 d , refl

      abstract
        connected : isConnectedFun 14 (fst pushed)
        connected = cf-up 8 6 d (isConnectedComp (fst Axis.b) _ 6
          (isConnectedFunSubtr 6 1 _ Axis.b-connected)
          (isConnectedσ 2 {A = S₊∙ 3} (sphereConnected 3)))

      bij : BijectionIso (π'Gr 10 (S₊∙ 11)) (π'Gr 10 Y)
      BijectionIso.fun bij = π'∘∙Hom 10 pushed
      BijectionIso.inj bij = post-injective 10 pushed (isConnectedFunSubtr 13 1 _ connected)
      BijectionIso.surj bij = post-surjective 10 pushed (isConnectedFunSubtr 12 2 _ connected)
      base = invGroupEquiv (BijectionIsoToGroupEquiv bij)
      up-one = step R.Q 9 9 R.connected (8 , refl)

    abstract
      degree : T.∥ GroupIso G ℤGroup ∥₁
      degree = Tr.rec T.squash₁ (λ p → T.∣ chart p ∣₁)
        (fst (isConnectedPath 1 (isConnectedSubtr 2 10 (c-up 8 4 Axis.y-connected))
          (fst R.quotient north) north))
        where
        chart : fst R.quotient north ≡ north → GroupIso G ℤGroup
        chart p = compGroupIso (GroupEquiv→GroupIso up-one)
          (compGroupIso (GroupEquiv→GroupIso (π'Iso {A = Susp∙ (typ R.Q)} {B = Y} 10 (R.quotient , p)))
            (compGroupIso (GroupEquiv→GroupIso base) (πₙ'Sⁿ≅ℤ 10)))

      cancel : (n : ℕ) (x : fst G) → pos (suc n) ℤ[ G ]· x ≡ 1π' 10 → x ≡ 1π' 10
      cancel n x p = T.rec (ST.squash₂ _ _) (λ e → Integer.cancel G e n x p) degree

-- A three-torsion class in π₁₀ of the fibre of S⁴ → J₂(S⁴)
-- cannot project to a nonzero suspension. The quotient by the rim
-- has torsion-free π₁₀, and the rim itself has top coefficient ±2.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.Equiv using (invEq; secEq)
open import Cubical.Foundations.GroupoidLaws using (lUnit)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.Data.Sigma using (ΣPathP)
open import Cubical.HITs.Sn using (S₊∙; sphereConnected)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.Pushout as P
open import Cubical.Homotopy.Connected using (isConnectedFunSubtr; isConnectedSubtr)
open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'∘∙Hom; 1π')
open import Cubical.Homotopy.Group.LES using (module π'LES)
open import Cubical.Homotopy.Group.SuspensionMap using (suspMapπ'Hom)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInIm)
open import Cubical.Algebra.Group.MorphismProperties using (invGroupEquiv)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import RimSphere using (module M)
open import StableStems.Range using (suspension-step)
open import SuspendedClasses using (pointed)
import StemSeven.JamesReading as J
import FibreConeExcision as Excision

b : S₊∙ 4 →∙ J.stage
b = P.inr , refl
module L = π'LES b
E = suspMapπ'Hom {A = S₊∙ 3} 8

private
  open IsGroupHom
  module A = RimProjection.At 8
  module K = Excision.Attachment 9 7 4 refl (sphereConnected 7) M.rim
    (isConnectedFunSubtr 5 5 _ M.rim-connected)
  H = π'Gr 9 M.Q.fib
  p = M.Q.fib→A 9
  j = π'∘∙Hom 9 K.j
  r = π'∘∙Hom 9 M.rim
  σ = fst (suspension-step 8 5 1 refl)

  -- Shift the endpoint of the path in the fibre to the cone vertex.
  move : L.fib →∙ M.Q.fib
  fst move (u , w) = u , w ∙ snd M.bottom
  snd move = ΣPathP (refl , sym (lUnit (snd M.bottom)))
  change = π'∘∙Hom 9 move

  abstract
    natural : (x : π' 10 L.fib) → fst p (fst change x) ≡ fst (L.fib→A 9) x
    natural = ST.elim (λ _ → ST.isSetPathImplicit) λ u →
      pointed (isConnectedSubtr 3 2 (sphereConnected 4)) _ _ refl

    spherical : (n : ℕ) (x : fst H) → pos (suc n) ℤ[ H ]· x ≡ 1π' 10 → isInIm r x
    spherical n x h = K.kernel x (RimDegree.cancel n (fst j x)
      (sym (homPresℤ· j x (pos (suc n))) ∙ cong (fst j) h ∙ pres1 (snd j)))

    twice : (v : fst A.B) → (z : fst A.D) → fst A.post v ≡ fst E z →
      pos 2 ℤ[ A.B ]· v ≡ 1π' 10
    twice v z eq = cong (pos 2 ℤ[ A.B ]·_) (sym (secEq σ v))
      ∙ A.twice (invEq σ v)
        (cong (fst A.top) (cong (fst A.post) (secEq σ v) ∙ eq) ∙ cong fst (A.tail z))

    kill : (x : fst H) → pos 3 ℤ[ H ]· x ≡ 1π' 10 →
      (z : fst A.D) → fst p x ≡ fst E z → x ≡ 1π' 10
    kill x h z e = T.rec (ST.squash₂ _ _) (λ { (v , t) →
      let two = cong (pos 2 ℤ[ H ]·_) (sym t)
            ∙ sym (homPresℤ· r v (pos 2))
            ∙ cong (fst r) (twice v z (sym (A.compare v) ∙ cong (fst p) t ∙ e))
            ∙ pres1 (snd r)
      in sym (GroupStr.·IdR (snd H) x)
        ∙ cong (GroupStr._·_ (snd H) x) (sym two) ∙ h }) (spherical 2 x h)

abstract
  at-vertex : (x : π' 10 M.Q.fib) → pos 3 ℤ[ H ]· x ≡ 1π' 10 →
    (z : π' 9 (S₊∙ 3)) → fst (M.Q.fib→A 9) x ≡ fst E z → z ≡ 1π' 9
  at-vertex x h z e = sym (cong snd (A.tail z)) ∙ cong (snd ∘ invEq A.e)
    (sym e ∙ cong (fst p) (kill x h z e) ∙ pres1 (snd p))
    ∙ cong snd (pres1 (snd (invGroupEquiv A.A.splitting)))

  reflect : (x : π' 10 L.fib) → pos 3 ℤ[ π'Gr 9 L.fib ]· x ≡ 1π' 10 →
    (z : π' 9 (S₊∙ 3)) → fst (L.fib→A 9) x ≡ fst E z → z ≡ 1π' 9
  reflect x h z e = at-vertex (fst change x)
    (sym (homPresℤ· change x (pos 3)) ∙ cong (fst change) h ∙ pres1 (snd change))
    z (natural x ∙ e)
